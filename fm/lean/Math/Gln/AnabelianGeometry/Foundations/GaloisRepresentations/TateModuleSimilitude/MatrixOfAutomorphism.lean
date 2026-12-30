import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Part05

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace MatrixOfAutomorphism

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians Matrix

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def galoisActionOnQuotient (T : ThetaVarietyData K Ω) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ y ∈ T.Λ, σ • y ∈ T.Λ) : ThetaQuotientGroup T →+ ThetaQuotientGroup T :=
  QuotientAddGroup.map T.Λ T.Λ (DistribSMul.toAddMonoidHom T.M σ)
    fun y hy => AddSubgroup.mem_comap.2 (hσ y hy)

theorem sbar_cl_eq_cl_smul (T : ThetaVarietyData K Ω) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ y ∈ T.Λ, σ • y ∈ T.Λ) (A : T.M) :
    galoisActionOnQuotient T σ hσ (cl T A) = cl T (σ • A) := rfl

theorem sbar_sbar_inv (T : ThetaVarietyData K Ω) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ y ∈ T.Λ, σ • y ∈ T.Λ)
    (hσ' : ∀ y ∈ T.Λ, σ⁻¹ • y ∈ T.Λ) (z : ThetaQuotientGroup T) : galoisActionOnQuotient T σ hσ (galoisActionOnQuotient T σ⁻¹ hσ' z) = z := by
  induction z using QuotientAddGroup.induction_on with
  | H X =>
    show cl T (σ • σ⁻¹ • X) = cl T X
    rw [smul_inv_smul]

theorem mat_ex (hMx1 : TorsionMapsHaveIntegralMatrices) (T : ThetaVarietyData K Ω) {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n]
    (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (hk : ∀ x, ι x = 0 ↔ ∀ i, ‖x i‖ ≤ 1)
    (hr : ∀ y, y ∈ ι.range ↔ ∃ j : ℕ, l ^ j • y = 0) (u : ThetaQuotientGroup T →+ ThetaQuotientGroup T) :
    ∃ g : Matrix n n ℚ_[l], (∀ x, u (ι x) = ι (g *ᵥ x)) ∧ (∀ i j, ‖g i j‖ ≤ 1) ∧
      ∀ g' : Matrix n n ℚ_[l], (∀ x, u (ι x) = ι (g' *ᵥ x)) → g' = g := by
  obtain ⟨⟨g, hg, hu⟩, hint⟩ := hMx1 (ThetaQuotientGroup T) (ThetaQuotientGroup T) l n n ι ι (u.comp ι.range.subtype) hk hk hr
  exact ⟨g, hg, hint g hg, fun g' hg' => hu g' hg'⟩

theorem gl_ex (hMx1 : TorsionMapsHaveIntegralMatrices) (T : ThetaVarietyData K Ω) {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n]
    (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (hk : ∀ x, ι x = 0 ↔ ∀ i, ‖x i‖ ≤ 1)
    (hr : ∀ y, y ∈ ι.range ↔ ∃ j : ℕ, l ^ j • y = 0) (σ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ y ∈ T.Λ, σ • y ∈ T.Λ) (hσ' : ∀ y ∈ T.Λ, σ⁻¹ • y ∈ T.Λ) :
    ∃ g : Matrix n n ℚ_[l], GlS ι σ g ∧ IsUnit g ∧ (∀ i j, ‖g i j‖ ≤ 1) := by
  obtain ⟨g, hg, hgi, -⟩ := mat_ex hMx1 T ι hk hr (galoisActionOnQuotient T σ hσ)
  obtain ⟨g', hg', -, -⟩ := mat_ex hMx1 T ι hk hr (galoisActionOnQuotient T σ⁻¹ hσ')
  obtain ⟨e, -, -, he⟩ := mat_ex hMx1 T ι hk hr (AddMonoidHom.id _)
  have h1 : (1 : Matrix n n ℚ_[l]) = e := he 1 fun x => by simp
  have h2 : g * g' = e := he (g * g') fun x => by
    rw [← mulVec_mulVec, ← hg, ← hg', sbar_sbar_inv]
    rfl
  have hgg : g * g' = 1 := h2.trans h1.symm
  refine ⟨g, fun x A hA => ?_, ?_, hgi⟩
  · rw [← hg, hA, sbar_cl_eq_cl_smul]
  · rw [Matrix.isUnit_iff_isUnit_det]
    have := congrArg Matrix.det hgg
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact IsUnit.of_mul_eq_one _ this

end MatrixOfAutomorphism
end G
end PadicSections
