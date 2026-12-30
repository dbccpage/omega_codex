import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceEquivariance.ChainRuleFactor

open Classical

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem isForwardDifferentialMap_push_point (hAu0 : CurveAutomorphismProperties) (hDe2 : DerivationStatementTwo) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {C' : Cv K Ω} (hC' : C'.IsCurveModel) (Δ' : CoordinateDerivation₂ C') {P : C'.CurvePlace₂}
    (hP : C'.IsGenericPointOver (k0 K k Ω) P) {X : C.Dv} {A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0} (hA : IsForwardDifferentialMap k Δ Δ' P X A)
    {γ : C'.F ≃ₐ[Ω] C'.F} (hγ : γ ∈ RationalAutomorphisms k C') :
    IsForwardDifferentialMap k Δ Δ' (B.HPlace.push (ka γ) P) X
      (FormAutomorphismLinearMap Δ' γ (hAu0 p K k Ω hp hU C' hC' Δ' γ hγ).1 ∘ₗ A) := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  intro D₂ δ₂ g hF hLf hδ hLe h hh
  rw [pointField_push_rationalAutomorphism hγ] at hLf hLe
  have hc := automorphismDerivativeFactor_mem_functionsOver hDe2 hp hU hC' Δ' hγ
  have hv := value_ne_zero_of_generic hC' hP hc (automorphismDerivativeFactor_ne hDe2 hp hU hC' Δ' hγ)
  set v := C'.vl P (AutomorphismDerivativeFactor Δ' γ) with hvdef
  have hvE : v⁻¹ ∈ C'.ptF (k0 K k Ω) P :=
    IntermediateField.inv_mem _ (IntermediateField.subset_adjoin _ _
      (Or.inr ⟨_, hc, mem_place_of_generic hP hc, rfl⟩))
  obtain ⟨hm, hval⟩ := hA _ _ g (fl_of_fl_push hDe2 hp hU hC' Δ' hγ hP hF) (lf_const_mul hLf hvE)
    (by simp [hδ]) hLe h hh
  rw [av_algebraMap_mul hp hU hC Δ] at hval
  refine ⟨sh_mem_functionsOver hAu0 hDe2 hp hU hC' Δ' hγ hm, ?_⟩
  rw [LinearMap.comp_apply, formAutomorphismLinearMap_apply, formAction_eq_mul_automorphismDerivativeFactor hDe2 hp hU hC' Δ' hγ,
    vl_push_apply, PlaceValueLinearity.value_mul₃ C' hC'.1 P _ _ (mem_place_of_generic hP hm) (mem_place_of_generic hP hc),
    hval, ← hvdef, mul_comm, ← mul_assoc, mul_inv_cancel₀ hv, one_mul]

theorem adeleCorrespondence_of_push_place (hAu0 : CurveAutomorphismProperties) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (Δ : CoordinateDerivation₂ C) {C' : Cv K Ω} (hC' : C'.IsCurveModel) (Δ' : CoordinateDerivation₂ C') {P : C'.CurvePlace₂} {X : C.Dv}
    {γ : C'.F ≃ₐ[Ω] C'.F} (hγ : γ ∈ RationalAutomorphisms k C') {ξ : C.CurvePlace₂ →₀ C.F} {ζ : C'.CurvePlace₂ →₀ C'.F}
    (hP : PhR k p Δ Δ' (B.HPlace.push (ka γ) P) X ξ ζ) :
    PhR k p Δ Δ' P X ξ (AdeleTransport γ ζ) := by
  have hi := inv_mem_rationalAutomorphisms hγ
  have H := hAu0 p K k Ω hp hU C' hC' Δ' γ hγ
  refine ⟨fun U => ?_, fun U hU' => ?_, fun s u rd rp u' rd' rp' hs hR hR' f Df Y' hf hD hsupp => ?_⟩
  · rw [adeleTransport_apply']; exact (hi _).1 (hP.1 _)
  · rw [adeleTransport_supp] at hU'
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hU'
    exact rational_point_push_of_rational_aut hi le_rfl (hP.2.1 W hW)
  · have key := hP.2.2 s u rd rp u' rd' rp' hs hR hR' f Df Y' hf hD hsupp
    have e : ζ (B.HPlace.push (ka γ) (rp' P)) = γ (AdeleTransport γ ζ (rp' P)) := by
      rw [adeleTransport_apply']; simp [AlgEquiv.aut_inv]
    rwa [H.2.2.2.2.2.2.2.2 s u' rd' rp' hs hR' P, e, vl_push_apply] at key

theorem isBackwardDifferentialMap_push_point (hAu0 : CurveAutomorphismProperties) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (Δ : CoordinateDerivation₂ C) {C' : Cv K Ω} (hC' : C'.IsCurveModel) (Δ' : CoordinateDerivation₂ C') {P : C'.CurvePlace₂} {X : C.Dv}
    {Bm : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0} (hB : IsBackwardDifferentialMap k p Δ Δ' P X Bm) {γ : C'.F ≃ₐ[Ω] C'.F}
    (hγ : γ ∈ RationalAutomorphisms k C') :
    IsBackwardDifferentialMap k p Δ Δ' (B.HPlace.push (ka γ) P) X
      (Bm ∘ₗ FormAutomorphismLinearMap Δ' γ⁻¹ (hAu0 p K k Ω hp hU C' hC' Δ' γ⁻¹ (inv_mem_rationalAutomorphisms hγ)).1) := by
  intro ξ ζ hξ hP η
  rw [LinearMap.comp_apply]
  have key := hB ξ (AdeleTransport γ ζ) hξ (adeleCorrespondence_of_push_place hAu0 hp hU Δ hC' Δ' hγ hP)
    (FormAutomorphismLinearMap Δ' γ⁻¹ (hAu0 p K k Ω hp hU C' hC' Δ' γ⁻¹ (inv_mem_rationalAutomorphisms hγ)).1 η)
  rw [← key, formAutomorphismLinearMap_apply,
    ← adelePairing_sh_eq_adeleTransport Δ' γ (hAu0 p K k Ω hp hU C' hC' Δ' γ hγ).2.2.2.2.2.1,
    formAction_formAction_inv hAu0 hp hU hC' Δ' hγ]

theorem targetAutEquivariance_of_premises (hAu0 : CurveAutomorphismProperties) (hDe2 : DerivationStatementTwo) (hSrA : SrA) (hSrB : SrB) : TargetAutEquivariance := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP X A Bm hX hA hB γ hγ A₂ B₂ hA₂ hB₂
  have hP' := genericPoint_pushforward hγ hP
  have hGX : IsPointFieldDegreeZeroDivisor k C (B.HPlace.push (ka γ) P) X := by
    unfold IsPointFieldDegreeZeroDivisor; rw [pointField_push_rationalAutomorphism hγ]; exact hX
  have eA := (hSrA p K k Ω hp hU C hC Δ C' hC' Δ' _ hP' X hGX).unique hA₂
    (isForwardDifferentialMap_push_point hAu0 hDe2 hp hU hC Δ hC' Δ' hP hA hγ)
  have eB := (hSrB p K k Ω hp hU C hC Δ C' hC' Δ' _ hP' X hGX).unique hB₂
    (isBackwardDifferentialMap_push_point hAu0 hp hU Δ hC' Δ' hB hγ)
  refine ⟨fun h => ?_, fun η η₂ hη => ?_⟩
  · rw [eA, LinearMap.comp_apply, formAutomorphismLinearMap_apply]
  · rw [eB, LinearMap.comp_apply]
    congr 1
    apply Subtype.ext
    rw [formAutomorphismLinearMap_apply, hη]
    have := formAction_formAction_inv hAu0 hp hU hC' Δ' (inv_mem_rationalAutomorphisms hγ) η
    rwa [inv_inv] at this

end PadicSections.G.Mv
