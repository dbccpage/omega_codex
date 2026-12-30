import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceEquivariance.ActionOnAdeles
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceEquivariance.Statement

open Classical

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem xk_adeleTransport {C : Cv K Ω} {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) {ξ : C.CurvePlace₂ →₀ C.F}
    (hξ : IsRationalRepartition k C ξ) : IsRationalRepartition k C (AdeleTransport γ ξ) := by
  have hi := inv_mem_rationalAutomorphisms hγ
  intro V
  rw [adeleTransport_apply']
  refine ⟨(hi _).1 (hξ _).1, fun hne => ?_⟩
  have h1 : ξ (B.HPlace.push (ka γ) V) ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
  have := rational_point_push_of_rational_aut hi le_rfl ((hξ _).2 h1)
  rwa [place_push_inv_push] at this

theorem adeleCorrespondence_of_push (hAu0 : CurveAutomorphismProperties) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {C' : Cv K Ω} (Δ' : CoordinateDerivation₂ C') {P : C'.CurvePlace₂} {X : C.Dv}
    {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) {ξ : C.CurvePlace₂ →₀ C.F} {ζ : C'.CurvePlace₂ →₀ C'.F}
    (hP : PhR k p Δ Δ' P (B.HDiv.push (ka γ) X) ξ ζ) :
    PhR k p Δ Δ' P X (AdeleTransport γ ξ) ζ := by
  have Hg := hAu0 p K k Ω hp hU C hC Δ γ hγ
  refine ⟨hP.1, hP.2.1, fun s u rd rp u' rd' rp' hs hR hR' f Df Y' hf hD hsupp => ?_⟩
  have key := hP.2.2 s u rd rp u' rd' rp' hs hR hR' (γ f) (B.HDiv.push (ka γ) Df)
    (B.HDiv.push (ka γ) Y') ((map_ne_zero γ).2 hf) (isDivOf_push_automorphism γ hD) (by
      intro x hx hmem
      rw [← map_add, ← map_nsmul, ← map_sub, support_push_automorphism] at hx
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hx
      rw [Hg.2.2.2.2.2.2.2.2 s u rd rp hs hR x₀] at hmem
      apply hsupp x₀ hx₀
      rw [Finsupp.mem_support_iff, adeleTransport_apply']
      rw [Finsupp.mem_support_iff] at hmem
      exact fun h0 => hmem ((map_eq_zero_iff _ (γ⁻¹).injective).1 h0))
  rwa [← Hg.2.2.2.2.1, adelePairing_sh_eq_adeleTransport Δ γ Hg.2.2.2.2.2.1] at key

theorem isBackwardDifferentialMap_push_divisor (hAu0 : CurveAutomorphismProperties) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {C' : Cv K Ω} (Δ' : CoordinateDerivation₂ C') {P : C'.CurvePlace₂} {X : C.Dv}
    {Bm : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0} (hB : IsBackwardDifferentialMap k p Δ Δ' P X Bm) {γ : C.F ≃ₐ[Ω] C.F}
    (hγ : γ ∈ RationalAutomorphisms k C) :
    IsBackwardDifferentialMap k p Δ Δ' P (B.HDiv.push (ka γ) X)
      (FormAutomorphismLinearMap Δ γ (hAu0 p K k Ω hp hU C hC Δ γ hγ).1 ∘ₗ Bm) := by
  intro ξ ζ hξ hP η
  rw [LinearMap.comp_apply, formAutomorphismLinearMap_apply,
    adelePairing_sh_eq_adeleTransport Δ γ (hAu0 p K k Ω hp hU C hC Δ γ hγ).2.2.2.2.2.1]
  exact hB _ ζ (xk_adeleTransport hγ hξ) (adeleCorrespondence_of_push hAu0 hp hU hC Δ Δ' hγ hP) η

theorem sourceAutEquivariance_of_premises (hAu0 : CurveAutomorphismProperties) (hDe2 : DerivationStatementTwo) (hSrA : SrA) (hSrB : SrB) : SourceAutEquivariance := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP X A Bm hX hA hB γ hγ A₂ B₂ hA₂ hB₂
  have hE : k0 K k Ω ≤ C'.ptF (k0 K k Ω) P := fun x hx =>
    IntermediateField.subset_adjoin _ _ (Or.inl hx)
  have Hg := hAu0 p K k Ω hp hU C hC Δ γ hγ
  have hGX : IsPointFieldDegreeZeroDivisor k C P (B.HDiv.push (ka γ) X) :=
    ⟨(Hg.2.2.2.2.2.2.1 _ hE).2.1 X hX.1, divisor_push_mem_div0 γ hX.2⟩
  have eA := (hSrA p K k Ω hp hU C hC Δ C' hC' Δ' P hP _ hGX).unique hA₂
    (isForwardDifferentialMap_push_divisor hAu0 hDe2 hp hU hC Δ Δ' hA hγ)
  have eB := (hSrB p K k Ω hp hU C hC Δ C' hC' Δ' P hP _ hGX).unique hB₂
    (isBackwardDifferentialMap_push_divisor hAu0 hp hU hC Δ Δ' hB hγ)
  refine ⟨fun h h₂ hh => ?_, fun η => ?_⟩
  · rw [eA, LinearMap.comp_apply]
    congr 1
    apply Subtype.ext
    rw [formAutomorphismLinearMap_apply, hh]
    have := formAction_formAction_inv hAu0 hp hU hC Δ (inv_mem_rationalAutomorphisms hγ) h
    rwa [inv_inv] at this
  · rw [eB, LinearMap.comp_apply, formAutomorphismLinearMap_apply]

end PadicSections.G.Mv
