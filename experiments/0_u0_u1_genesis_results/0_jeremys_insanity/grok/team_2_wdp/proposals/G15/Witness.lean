/-!
G15. Two Bool verifiers are both true while their jurisdiction bits differ
and their appeal bits differ.

Recomputed from `fm/lean/WitnessedDifference/WdpBatch6.lean` lines 450–473.
That module is not imported.
-/

set_option autoImplicit false

namespace GrokCosmos

structure VerifierPair where
  verifyReceipt : Nat → Bool
  jurisdiction : Nat → Bool
  appeal : Nat → Bool

def withStanding : VerifierPair where
  verifyReceipt := fun _ => true
  jurisdiction := fun _ => true
  appeal := fun _ => true

def withoutStanding : VerifierPair where
  verifyReceipt := fun _ => true
  jurisdiction := fun _ => false
  appeal := fun _ => false

theorem two_verifier_jurisdiction_split (r : Nat) :
    withStanding.verifyReceipt r = true ∧
    withoutStanding.verifyReceipt r = true ∧
    withStanding.jurisdiction r ≠ withoutStanding.jurisdiction r ∧
    withStanding.appeal r ≠ withoutStanding.appeal r := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have hj :
        withStanding.jurisdiction r = true ∧ withoutStanding.jurisdiction r = false :=
      ⟨rfl, rfl⟩
    rw [hj.1, hj.2]
    decide
  · have ha :
        withStanding.appeal r = true ∧ withoutStanding.appeal r = false :=
      ⟨rfl, rfl⟩
    rw [ha.1, ha.2]
    decide

end GrokCosmos
