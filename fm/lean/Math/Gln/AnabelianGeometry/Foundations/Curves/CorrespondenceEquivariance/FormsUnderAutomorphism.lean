import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceEquivariance.PushforwardOfDivisor

open Classical

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem formAction_formAction_inv (hAu0 : CurveAutomorphismProperties) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) (h : C.F) :
    Δ.sh γ (Δ.sh γ⁻¹ h) = h := by
  have H := hAu0 p K k Ω hp hU C hC Δ γ⁻¹ (inv_mem_rationalAutomorphisms hγ)
  rw [← H.2.2.1 γ hγ h, mul_inv_cancel, H.2.1]

theorem sh_mem_functionsOver (hAu0 : CurveAutomorphismProperties) (hDe2 : DerivationStatementTwo) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) {h : C.F}
    (hh : h ∈ C.FunctionSubfieldOver (k0 K k Ω)) : Δ.sh γ h ∈ C.FunctionSubfieldOver (k0 K k Ω) := by
  have ht0 : Δ.t₀ ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl Δ.h₀)
  exact Subfield.mul_mem _ ((hγ h).1 hh)
    (((hDe2 p K k Ω hp hU C hC Δ).2.2.2 (k0 K k Ω)).2 _ ((hγ _).1 ht0))

theorem isForwardDifferentialMap_push_divisor (hAu0 : CurveAutomorphismProperties) (hDe2 : DerivationStatementTwo) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {C' : Cv K Ω} (Δ' : CoordinateDerivation₂ C') {P : C'.CurvePlace₂} {X : C.Dv}
    {A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0} (hA : IsForwardDifferentialMap k Δ Δ' P X A) {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) :
    IsForwardDifferentialMap k Δ Δ' P (B.HDiv.push (ka γ) X)
      (A ∘ₗ FormAutomorphismLinearMap Δ γ⁻¹ (hAu0 p K k Ω hp hU C hC Δ γ⁻¹ (inv_mem_rationalAutomorphisms hγ)).1) := by
  intro D δ g hFl hLf hδ hLe h₂ hh₂
  have hE : k0 K k Ω ≤ C'.ptF (k0 K k Ω) P := fun x hx =>
    IntermediateField.subset_adjoin _ _ (Or.inl hx)
  have hi := inv_mem_rationalAutomorphisms hγ
  have ht0 : Δ.t₀ ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl Δ.h₀)
  have hδ' : (fun f => γ⁻¹ (δ (γ f))) Δ.t₀ = 0 := by
    simp only
    rw [liftedDerivation_eq_zero_of_coordinate_eq_zero hp hU hC Δ hE hLf hδ (γ Δ.t₀) ((hγ _).1 ht0), map_zero]
  obtain ⟨hmem, hval⟩ := hA D _ _ hFl (lf_conj_automorphism hγ hE hLf) hδ' (localEquations_of_push hγ hE hLe)
    (FormAutomorphismLinearMap Δ γ⁻¹ (hAu0 p K k Ω hp hU C hC Δ γ⁻¹ hi).1 h₂)
    (sh_mem_functionsOver hAu0 hDe2 hp hU hC Δ hi hh₂)
  refine ⟨hmem, hval.trans ?_⟩
  rw [← av_push_eq_av_conj Δ γ (hAu0 p K k Ω hp hU C hC Δ γ hγ).2.2.2.2.2.1, formAutomorphismLinearMap_apply,
    formAction_formAction_inv hAu0 hp hU hC Δ hγ]

end PadicSections.G.Mv
