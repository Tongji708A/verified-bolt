import Mathlib.Data.Int.Basic

/-!
Soundness extractor for Bolt balance updates (Green & Miers, CCS 2017).

A modular update preserves the channel sum modulo `p` even when a payment
exceeds the customer balance, because a negative residue wraps into a large
nonnegative representative. That wrap mints a full modulus of coins in the
integer close. A range proof `0 ≤ v ≤ bC` blocks the wrap, and a channel whose
nonnegative balances already sit strictly below `p` has modular sum equal to
the integer sum.
-/

namespace VerifiedBolt.BoltSoundnessExtractor

/-- Concrete field prime used by the underflow counterexample. -/
def toyPrime : ℤ := 17

/-- Customer balance before the underpaying update. -/
def toyCustomer : ℤ := 2

/-- Merchant balance before the underpaying update. -/
def toyMerchant : ℤ := 3

/-- Payment that exceeds the customer balance. -/
def toyPayment : ℤ := 5

/-- Wrapped customer balance `(bC - v) % p`. -/
def wrappedCustomer : ℤ := (toyCustomer - toyPayment) % toyPrime

/-- Wrapped merchant balance `(bM + v) % p`. -/
def wrappedMerchant : ℤ := (toyMerchant + toyPayment) % toyPrime

/-- Paying more than `bC` keeps the sum modulo `p` while the integer close grows by `p`. -/
theorem modular_underflow_inflates_integer_payout_without_range_proof :
    (wrappedCustomer + wrappedMerchant) % toyPrime = (toyCustomer + toyMerchant) % toyPrime ∧
      wrappedCustomer = 14 ∧
      wrappedMerchant = 8 ∧
      wrappedCustomer + wrappedMerchant = 22 ∧
      toyCustomer + toyMerchant = 5 ∧
      wrappedCustomer + wrappedMerchant > toyCustomer + toyMerchant := by
  decide

/-- A range proof keeps both balances nonnegative and conserves the integer sum. -/
theorem integer_range_proof_prevents_inflation (v bC bM : ℤ) (hv : 0 ≤ v ∧ v ≤ bC) (hm : 0 ≤ bM) :
    0 ≤ bC - v ∧ 0 ≤ bM + v ∧ (bC - v) + (bM + v) = bC + bM := by
  omega

/-- Unblinding the next state before revoking the current one leaves two distinct live states. -/
theorem premature_unblind_before_revoke_creates_two_valid_states
    (revoked issued : ℤ → Prop) (seq0 : ℤ)
    (hOld : ¬ revoked seq0) (hIssued : issued (seq0 + 1))
    (hLive : ∀ s, issued s → ¬ revoked s) :
    seq0 ≠ seq0 + 1 ∧ ¬ revoked seq0 ∧ ¬ revoked (seq0 + 1) := by
  refine ⟨?_, hOld, hLive (seq0 + 1) hIssued⟩
  omega

/-- Nonnegative balances whose sum is already below the modulus need no wrap. -/
theorem bounded_channel_sum_fits_below_modulus (bC bM p : ℤ) (hc : 0 ≤ bC) (hm : 0 ≤ bM)
    (hs : bC + bM < p) : (bC + bM) % p = bC + bM := by
  have hNonneg : 0 ≤ bC + bM := by omega
  exact Int.emod_eq_of_lt hNonneg hs

end VerifiedBolt.BoltSoundnessExtractor
