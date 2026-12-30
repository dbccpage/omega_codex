import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.DefectSmooth
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.dft_cocycle (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) : H.dft ∈ Z2 H.rep ⊤ := by
  refine ⟨H.dft_smooth, fun a b d _ _ _ => ?_⟩
  have hxa : IsUnit (x a).det := H.det_x a.2
  have key : (1 + multiplicativityDefectMatrix x (a * b) d) * (1 + multiplicativityDefectMatrix x a b) * (x a * x b * x d)
      = (1 + multiplicativityDefectMatrix x a (b * d)) * (1 + x a * multiplicativityDefectMatrix x b d * (x a)⁻¹) * (x a * x b * x d) := by
    have e1 := H.one_add_multiplicativityDefectMatrix_mul a b
    have e2 := H.one_add_multiplicativityDefectMatrix_mul (a * b) d
    have e3 := H.one_add_multiplicativityDefectMatrix_mul b d
    have e4 := H.one_add_multiplicativityDefectMatrix_mul a (b * d)
    simp only [Subgroup.coe_mul] at e1 e2 e3 e4
    rw [← e1] at e2
    rw [← e3, ← mul_assoc (a : 𝔾 p)] at e4
    have e5 : (1 + x a * multiplicativityDefectMatrix x b d * (x a)⁻¹) * x a = x a * (1 + multiplicativityDefectMatrix x b d) := by
      rw [add_mul, one_mul, mul_assoc (_ * _) _ (x a), Matrix.nonsing_inv_mul _ hxa, mul_one, mul_add, mul_one]
    calc _ = x ((a : 𝔾 p) * b * d) := by rw [← e2]; simp only [mul_assoc]
      _ = (1 + multiplicativityDefectMatrix x a (b * d)) * (x a * ((1 + multiplicativityDefectMatrix x b d) * (x b * x d))) := e4.symm
      _ = _ := by rw [← mul_assoc (x a) (1 + multiplicativityDefectMatrix x b d), ← e5]; simp only [mul_assoc]
  have hu : IsUnit (x a * x b * x d) := by
    refine (H.isUnit_solution_mul_solution a b).mul ?_
    exact (Matrix.isUnit_iff_isUnit_det _).2 (H.det_x d.2)
  have h2 := hu.mul_right_cancel key
  show H.dft (a * b) d + H.dft a b = H.rep a (H.dft b d) + H.dft a (b * d)
  simp only [Hyp.dft]
  rw [H.rep_apply, ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
  change multiplicativityDefectMatrix x (a * b) d + multiplicativityDefectMatrix x a b - (x a * multiplicativityDefectMatrix x b d * (x a)⁻¹ + multiplicativityDefectMatrix x a (b * d)) ∈
    (IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule
  have hC : x a * multiplicativityDefectMatrix x b d * (x a)⁻¹ ∈ IdealSmulOrder 𝒜 𝔟 := conj_mem_smul (H.nrm_x a.2) (H.multiplicativityDefectMatrix_mem b d)
  have hE := H.multiplicativityDefectMatrix_mem a (b * d)
  have hP := H.multiplicativityDefectMatrix_mem (a * b) d
  generalize x a * multiplicativityDefectMatrix x b d * (x a)⁻¹ = C at h2 hC ⊢
  have h3 : multiplicativityDefectMatrix x (a * b) d + multiplicativityDefectMatrix x a b - (C + multiplicativityDefectMatrix x a (b * d))
      = multiplicativityDefectMatrix x a (b * d) * C - multiplicativityDefectMatrix x (a * b) d * multiplicativityDefectMatrix x a b := by
    rw [add_mul, add_mul, one_mul, one_mul, mul_add, mul_add, mul_one, mul_one] at h2
    linear_combination (norm := abel) h2
  rw [h3]
  exact Submodule.smul_mono_left (Ideal.mul_mono_left H.b_le)
    (sub_mem (mul_mem_smul_smul hE hC) (mul_mem_smul_smul hP (H.multiplicativityDefectMatrix_mem a b)))

end ArtinAllFieldsProofs.OrderLiftingStep
