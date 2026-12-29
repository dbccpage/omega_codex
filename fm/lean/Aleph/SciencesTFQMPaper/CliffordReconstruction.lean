import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Ring.Commute

/-! The volume element of three supplied Clifford generators. The identities apply
in particular to the endomorphism ring of a rational vector space. -/

namespace TFQM.CliffordReconstruction

variable {R : Type*} [Ring R]

/-- The ordered product determines the sign of the resulting complex structure. -/
def volume (a b c : R) : R := a * b * c

theorem volume_relations (a b c : R)
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hab : b * a = -(a * b)) (hac : c * a = -(a * c))
    (hbc : c * b = -(b * c)) :
    volume a b c * volume a b c = -1 ∧
      Commute (volume a b c) a ∧ Commute (volume a b c) b ∧
        Commute (volume a b c) c := by
  have ca₁ : volume a b c * a = b * c := calc
    volume a b c * a = a * (b * (c * a)) := by unfold volume; noncomm_ring
    _ = a * (-(b * a) * c) := by rw [hac]; noncomm_ring
    _ = (a * a) * b * c := by rw [hab, neg_neg]; noncomm_ring
    _ = b * c := by simp [ha]
  have ca₂ : a * volume a b c = b * c := by
    simp [volume, ← mul_assoc, ha]
  have cb₁ : volume a b c * b = -(a * c) := calc
    volume a b c * b = a * b * (c * b) := by unfold volume; noncomm_ring
    _ = - (a * (b * b) * c) := by rw [hbc]; noncomm_ring
    _ = -(a * c) := by simp [hb]
  have cb₂ : b * volume a b c = -(a * c) := calc
    b * volume a b c = (b * a) * b * c := by unfold volume; noncomm_ring
    _ = -(a * (b * b) * c) := by rw [hab]; noncomm_ring
    _ = -(a * c) := by simp [hb]
  have cc₁ : volume a b c * c = a * b := by simp [volume, mul_assoc, hc]
  have cc₂ : c * volume a b c = a * b := calc
    c * volume a b c = (c * a) * b * c := by unfold volume; noncomm_ring
    _ = -(a * (c * b) * c) := by rw [hac]; noncomm_ring
    _ = (a * b) * (c * c) := by rw [hbc]; noncomm_ring
    _ = a * b := by simp [hc]
  refine ⟨?_, ca₁.trans ca₂.symm, cb₁.trans cb₂.symm, cc₁.trans cc₂.symm⟩
  calc
    volume a b c * volume a b c = (a * b) * (c * volume a b c) := by
      simp only [volume, mul_assoc]
    _ = (a * (b * a)) * b := by rw [cc₂]; noncomm_ring
    _ = -((a * a) * (b * b)) := by rw [hab]; noncomm_ring
    _ = -1 := by simp [ha, hb]

end TFQM.CliffordReconstruction
