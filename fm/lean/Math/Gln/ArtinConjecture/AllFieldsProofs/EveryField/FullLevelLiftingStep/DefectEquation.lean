import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

def multiplicativityDefectMatrix (x : 𝔾 p → Mat n R) (a b : D.k.toSubgroup) : Mat n R := x (a * b) * (x a * x b)⁻¹ - 1

theorem Hyp.isUnit_solution_mul_solution (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (a b : D.k.toSubgroup) : IsUnit (x a * x b) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul]
  exact (H.det_x a.2).mul (H.det_x b.2)

theorem Hyp.multiplicativityDefectMatrix_mem (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (a b : D.k.toSubgroup) : multiplicativityDefectMatrix x a b ∈ IdealSmulOrder 𝒜 𝔟 :=
  H.dft_mem a b

theorem Hyp.one_add_multiplicativityDefectMatrix_mul (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (a b : D.k.toSubgroup) :
    (1 + multiplicativityDefectMatrix x a b) * (x a * x b) = x (a * b) := by
  rw [multiplicativityDefectMatrix, add_sub_cancel, mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (H.isUnit_solution_mul_solution a b)),
    mul_one]

theorem Hyp.dft_eq_of (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {a b a' b' : D.k.toSubgroup}
    (h : multiplicativityDefectMatrix x a' b' - multiplicativityDefectMatrix x a b ∈ (IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) : H.dft a' b' = H.dft a b :=
  (Submodule.Quotient.eq _).2 h

theorem Hyp.dft_eq_of_factors (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {a b a' b' : D.k.toSubgroup} {f g : Mat n R}
    (hf : f ∈ (IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule)
    (hg : g ∈ (IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule)
    (hu : x (a' * b') = (1 + f) * x (a * b)) (hw : x a' * x b' = (1 + g) * (x a * x b)) : H.dft a' b' = H.dft a b := by
  have h1 := H.one_add_multiplicativityDefectMatrix_mul a' b'
  rw [hu, hw, ← H.one_add_multiplicativityDefectMatrix_mul a b, ← mul_assoc, ← mul_assoc (1 + f)] at h1
  have h2 := (H.isUnit_solution_mul_solution a b).mul_right_cancel h1
  refine H.dft_eq_of ?_
  have h3 : multiplicativityDefectMatrix x a' b' - multiplicativityDefectMatrix x a b = f + f * multiplicativityDefectMatrix x a b - g - multiplicativityDefectMatrix x a' b' * g := by
    rw [add_mul, add_mul, one_mul, one_mul, mul_add, mul_add, mul_one, mul_one] at h2
    linear_combination (norm := abel) h2
  rw [h3]
  exact sub_mem (sub_mem (add_mem hf (mul_mem_smul_left hf (mem_A_of_smul (H.multiplicativityDefectMatrix_mem a b)))) hg)
    (mul_mem_smul_right (mem_A_of_smul (H.multiplicativityDefectMatrix_mem a' b')) hg)

end ArtinAllFieldsProofs.OrderLiftingStep
