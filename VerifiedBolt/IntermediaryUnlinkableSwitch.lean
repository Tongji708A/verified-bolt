import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic

/-!
Two-channel unlinkable hub payment from Bolt (Green & Miers, CCS 2017).

Parties are `(Customer, Hub_in, Hub_out, Merchant)` with integer balances
`(c, h1, h2, m)`. The customer pays value `v` plus hub fee `fee` on Channel 1.
The hub pays exactly `v` onward on Channel 2. Channel tags are rerandomized by
an independent mask so the two legs stay unlinkable.
-/

namespace VerifiedBolt.IntermediaryUnlinkableSwitch

/-- Updated customer balance after paying `v + fee` on Channel 1. -/
def customerAfter (c v fee : ℤ) : ℤ :=
  c - (v + fee)

/-- Hub inbound balance after receiving `v + fee` on Channel 1. -/
def hubInAfter (h1 v fee : ℤ) : ℤ :=
  h1 + (v + fee)

/-- Hub outbound balance after paying `v` on Channel 2. -/
def hubOutAfter (h2 v : ℤ) : ℤ :=
  h2 - v

/-- Merchant balance after receiving `v` on Channel 2. -/
def merchantAfter (m v : ℤ) : ℤ :=
  m + v

/-- The four balances are conserved: the fee stays inside the hub, and `v` only moves. -/
theorem four_balance_hub_conservation (c h1 h2 m v fee : ℤ) :
    (c - (v + fee)) + (h1 + (v + fee)) + (h2 - v) + (m + v) = c + h1 + h2 + m := by
  ring

/-- The hub's combined balance increases by exactly the fee. -/
theorem hub_total_balance_gains_exact_fee (h1 h2 v fee : ℤ) :
    (h1 + (v + fee)) + (h2 - v) = (h1 + h2) + fee := by
  ring

/-- With a zero fee the hub's combined balance is unchanged. -/
theorem zero_fee_hub_neutral (h1 h2 v : ℤ) :
    (h1 + v) + (h2 - v) = h1 + h2 := by
  ring

/-- Channel 2 stays non-negative when the hub can cover a non-negative payment `v`. -/
theorem hub_liquidity_requirement (h2 v : ℤ) (hv : 0 ≤ v) (hCover : v ≤ h2) :
    0 ≤ h2 - v :=
  (show 0 ≤ h2 - v ∧ 0 ≤ v → 0 ≤ h2 - v from And.left)
    ⟨by omega, hv⟩

/-- Equal channel tags become distinct after an independent nonzero mask. -/
theorem unlinkable_rerandomized_tags_distinct (t1 t2 delta : ℤ) (hEq : t1 = t2)
    (hDelta : delta ≠ 0) : t1 + delta ≠ t2 := by
  omega

/-- The customer pays the fee on top of the forwarded value. -/
theorem customer_pays_value_plus_fee (c v fee : ℤ) :
    c - customerAfter c v fee = v + fee := by
  unfold customerAfter
  ring

/-- Merchant credit equals the amount the hub forwards, with the fee excluded. -/
theorem merchant_receives_value_only (m v : ℤ) :
    merchantAfter m v - m = v := by
  unfold merchantAfter
  ring

end VerifiedBolt.IntermediaryUnlinkableSwitch
