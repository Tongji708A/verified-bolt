# Verified Bolt Anonymous Payment Channels in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-bolt/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-bolt/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Bolt: Anonymous Payment Channels for Decentralized Currencies* by Matthew Green and Ian Miers (ACM CCS 2017, pp. 473–489 / [IACR ePrint 2016/701](https://eprint.iacr.org/2016/701)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Bolt** (21 machine-checked declarations across 4 modules, kernel trust level 0):

- **Blinded State Conservation (`BlindChannelStateToken.lean`)**: Proves `(bal_C - v) + (bal_M + v) = bal_C + bal_M` and homomorphic commitment rerandomization `C(b_C, b_M; r + Δr) = C(b_C, b_M; r) + C(0, 0; Δr)`!
- **Stale-State Revocation Deterrence (`RevocationTokenPenalty.lean`)**: Proves that broadcasting revoked state `seq_old < seq_cur` forfeits the cheater's entire channel balance to the honest counterparty (`payoff_sweep = Cap ≥ bal_honest_cur`)!
- **Unlinkable Hub Routing (`IntermediaryUnlinkableSwitch.lean`)**: Proves exact conservation `(c - (v + fee)) + (h1 + (v + fee)) + (h2 - v) + (m + v) = c + h1 + h2 + m` with hub net gain `+fee ≥ 0`.
- **Modular Underflow Attack & Range-Proof Guard (`BoltSoundnessExtractor.lean`)**: Exhibits an explicit modular wrap-around attack (`bal_C = 2, v = 5 (mod 17)` yielding fake post-debit balance `14 > 2` while preserving modular sum `(14 + 8) ≡ (2 + 3) mod 17`!) and proves soundness under integer range constraint `0 ≤ v ≤ bal_C`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Pedersen-style blinded channel state `(bal_C - v, bal_M + v)` conserving channel capacity `Cap` across blind rerandomization | `payment_step_conserves_channel_capacity`, `rerandomize_blind_homomorphic`, `payment_delta_commitment_update`, `sequential_payments_telescope`, `blind_bijection_hides_state` | [`BlindChannelStateToken.lean`](VerifiedBolt/BlindChannelStateToken.lean) |
| State-revocation token `(seq_old, revKey_old)` guaranteeing strictly higher merchant payoff upon stale-state broadcast `seq_old < seq_cur` | `revocation_sweep_conserves_capacity`, `merchant_strictly_gains_or_ties_on_cheat`, `strict_deterrence_when_cheater_has_positive_stake`, `latest_unrevoked_state_cannot_be_slashed`, `revoke_then_advance_unique_active_seq` | [`RevocationTokenPenalty.lean`](VerifiedBolt/RevocationTokenPenalty.lean) |
| Two-channel unlinkable hub transfer `(Customer ↔ Hub ↔ Merchant)` conserving global 4-balance sum and hub net balance (`0` or `+fee`) | `four_balance_hub_conservation`, `hub_total_balance_gains_exact_fee`, `zero_fee_hub_neutral`, `hub_liquidity_requirement`, `unlinkable_rerandomized_tags_distinct`, `customer_pays_value_plus_fee`, `merchant_receives_value_only` | [`IntermediaryUnlinkableSwitch.lean`](VerifiedBolt/IntermediaryUnlinkableSwitch.lean) |
| Modular balance-underflow minting (`bal_C - v < 0` wrapping modulo `p`) counterexample when range proof is omitted, plus non-negative solvency | `modular_underflow_inflates_integer_payout_without_range_proof`, `integer_range_proof_prevents_inflation`, `premature_unblind_before_revoke_creates_two_valid_states`, `bounded_channel_sum_fits_below_modulus` | [`BoltSoundnessExtractor.lean`](VerifiedBolt/BoltSoundnessExtractor.lean) |

Total machine-checked declarations audited: **21** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Modular Balance Wrap-Around Inflation Without Non-Negative Range Proof ([`BoltSoundnessExtractor.lean`](VerifiedBolt/BoltSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Blinded Pedersen commitments conserve `(bal_C - v) + (bal_M + v) ≡ Cap (mod p)` even when `v > bal_C`; over `𝔽_17`, paying `v = 5` from `bal_C = 2` wraps `bal_C' ≡ 14 (mod 17)`, inflating integer payout `14 + 8 = 22 > 5`!
   - **Our Solution**: We formalize this exact `mod 17` wrap-around inflation witness and prove integer capacity conservation under `0 ≤ v ≤ bal_C`.
2. **Double-Close Without Revocation Token Delivery Before Merchant Unblinds ([`RevocationTokenPenalty.lean`](VerifiedBolt/RevocationTokenPenalty.lean))**:
   - **Open Problem During Verification**: If the hub signs the new blind state token before receiving the old state's revocation token, the customer holds two unrevoked states simultaneously!
   - **Our Solution**: We model the atomic revoke-then-unblind state transition ensuring at most one unrevoked sequence number exists at every step.

## Scope

This repository mechanizes blinded channel commitments, revocation-token slashing, unlinkable hub balance conservation, and modular-underflow range guards of Bolt.

## Axiom Audit

[`VerifiedBolt/Audit/Axioms.lean`](VerifiedBolt/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedBolt/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_bolt,
  author       = {Xu, Hao},
  title        = {{Verified Bolt}: A {Lean~4} Formalization of Blinded Channel State Commitments, Revocation-Token Slashing, Unlinkable Hub Routing Conservation, and Balance-Underflow Guards},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-bolt}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Bolt: Anonymous Payment Channels for Decentralized Currencies* by Matthew Green and Ian Miers (ACM CCS 2017, pp. 473–489 / [IACR ePrint 2016/701](https://eprint.iacr.org/2016/701)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
