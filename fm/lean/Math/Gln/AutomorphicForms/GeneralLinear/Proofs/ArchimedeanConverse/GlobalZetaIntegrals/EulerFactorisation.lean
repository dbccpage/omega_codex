import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EulerFactorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.EulerProduct.AllPlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntegralEulerFactorisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.EulerProductAllPlaces (IwasawaSetAtPlaces step lim isClopen_unipotentCompact)

theorem main : ConverseTheoremPreliminaries.St_base → ReductionTheory.St_eu1 → RankinSelbergEulerFactorisation := by
  intro hb h1 k _ _ _ n S H E L hH hZ hI hE hL
  have hc := hb.cmp
  have hm := hb.mat
  have hcl : ∀ v : {v // v ∉ S}, IsClopen {g : G k n | NK v.1 g} := fun v => by
    obtain ⟨ϖ, c, hϖ, -⟩ := hE v.1 v.2
    exact isClopen_unipotentCompact h1 v.1 ϖ hϖ
  have hl := lim S H hH hI hcl
  have hs : ∀ (T : Finset {v // v ∉ S}) (v : {v // v ∉ S}), v ∉ T →
      ∫ g in IwasawaSetAtPlaces S n T, H g ∂qm k n 0 = (E v.1)⁻¹ * ∫ g in IwasawaSetAtPlaces S n (insert v T), H g ∂qm k n 0 := by
    intro T v hv
    obtain ⟨ϖ, c, hϖ, hr, hL⟩ := hE v.1 v.2
    have h2 := step hc hm h1 S H hH hZ hI hcl T v hv ϖ c hϖ hr
    by_cases h0 : ∫ g in IwasawaSetAtPlaces S n (insert v T), H g ∂qm k n 0 = 0
    · rw [h0] at h2 ⊢
      simp only [mul_zero] at h2 ⊢
      exact h2.unique hasSum_zero
    · have h2 := h2.mul_right (∫ g in IwasawaSetAtPlaces S n (insert v T), H g ∂qm k n 0)⁻¹
      simp only [mul_inv_cancel_right₀ h0] at h2
      have h3 := hL _ h2
      have he : E v.1 ≠ 0 := by
        intro h; rw [h, mul_zero] at h3; exact zero_ne_one h3
      field_simp at h3 ⊢
      exact h3
  have hp : ∀ T : Finset {v // v ∉ S}, ∫ g, H g ∂qm k n 0 = (∏ v ∈ T, (E v.1)⁻¹) * ∫ g in IwasawaSetAtPlaces S n T, H g ∂qm k n 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : IwasawaSetAtPlaces S n (∅ : Finset {v // v ∉ S}) = Set.univ := by ext; simp [IwasawaSetAtPlaces]
      rw [this, setIntegral_univ]; simp
    | insert v T hv ih => rw [ih, hs T v hv, Finset.prod_insert hv]; ring
  rw [HasProd, SummationFilter.unconditional_filter] at hL
  exact tendsto_nhds_unique (tendsto_const_nhds.congr hp) (hL.mul hl)

end GeneralLinearForms.Proofs₂.IntegralEulerFactorisation
