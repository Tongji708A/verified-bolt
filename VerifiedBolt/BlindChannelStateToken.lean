import Mathlib.Tactic.Ring

/-!
Blinded Pedersen-like channel state commitments from Bolt (Green & Miers, CCS 2017).

A channel state `(bC, bM)` is committed as `g1 * bC + g2 * bM + h * blind`.
Payment moves value `v` from the customer balance to the merchant balance and
rerandomizes the blind factor. Capacity is invariant, and the commitment updates
by the public delta `(g2 - g1) * v + h * dr`.
-/

namespace VerifiedBolt.BlindChannelStateToken

variable {R : Type*} [CommRing R]

/-- Blinded commitment to customer balance `bC` and merchant balance `bM`. -/
def stateCommit (g1 g2 h bC bM blind : R) : R :=
  g1 * bC + g2 * bM + h * blind

/-- One payment preserves total channel capacity. -/
theorem payment_step_conserves_channel_capacity (bC bM v : R) :
    (bC - v) + (bM + v) = bC + bM := by
  ring

/-- Adding `dr` to the blind factor adds `h * dr` to the commitment. -/
theorem rerandomize_blind_homomorphic (g1 g2 h bC bM r dr : R) :
    stateCommit g1 g2 h bC bM (r + dr) = stateCommit g1 g2 h bC bM r + h * dr := by
  unfold stateCommit
  ring

/-- A payment of `v` plus blind update `dr` changes the commitment by `(g2 - g1) * v + h * dr`. -/
theorem payment_delta_commitment_update (g1 g2 h bC bM r v dr : R) :
    stateCommit g1 g2 h (bC - v) (bM + v) (r + dr) =
      stateCommit g1 g2 h bC bM r + (g2 - g1) * v + h * dr := by
  unfold stateCommit
  ring

/-- Two successive payments still preserve total channel capacity. -/
theorem sequential_payments_telescope (bC bM v1 v2 : R) :
    ((bC - v1) - v2) + ((bM + v1) + v2) = bC + bM := by
  ring

/-- With generator `h = 1`, distinct blinds yield distinct commitments, so the blind is recoverable. -/
theorem blind_bijection_hides_state (g1 g2 bC bM r1 r2 : R)
    (hEq : stateCommit g1 g2 1 bC bM r1 = stateCommit g1 g2 1 bC bM r2) : r1 = r2 := by
  unfold stateCommit at hEq
  calc
    r1 = (g1 * bC + g2 * bM + r1) - (g1 * bC + g2 * bM) := by ring
    _ = (g1 * bC + g2 * bM + r2) - (g1 * bC + g2 * bM) := by
      rw [show g1 * bC + g2 * bM + r1 = g1 * bC + g2 * bM + r2 by
        simpa [one_mul] using hEq]
    _ = r2 := by ring

end VerifiedBolt.BlindChannelStateToken
