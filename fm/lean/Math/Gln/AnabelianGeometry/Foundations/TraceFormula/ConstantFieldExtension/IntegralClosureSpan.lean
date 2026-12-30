import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.BoundedFamily
import Gln.AnabelianGeometry.Foundations.Algebra.FiniteNormalization.Main
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange

theorem integralClosure_isFractionRing_isIntegrallyClosed (A E : Type) [CommRing A] [Field E] [Algebra A E] [FaithfulSMul A E] [Algebra.IsAlgebraic A E] :
    IsFractionRing (integralClosure A E) E ∧ IsIntegrallyClosed (integralClosure A E) := by
  have := (FaithfulSMul.algebraMap_injective A E).isDomain
  have := integralClosure.isFractionRing_of_algebraic (A := A) (L := E) fun x h => FaithfulSMul.algebraMap_injective A E (by simpa using h)
  exact ⟨this, (isIntegrallyClosed_iff E).2 fun {y} h => ⟨⟨y, isIntegral_trans y h⟩, rfl⟩⟩

theorem integralClosure_semilocal_and_principal (A E : Type) [CommRing A] [Field E] [Algebra A E] [FaithfulSMul A E] [Algebra.IsAlgebraic A E]
    [Ring.HasFiniteQuotients A] [Finite (MaximalSpectrum A)] [Module.Finite A (integralClosure A E)] :
    Finite (MaximalSpectrum (integralClosure A E)) ∧ IsPrincipalIdealRing (integralClosure A E) := by
  have := (integralClosure_isFractionRing_isIntegrallyClosed A E).2
  have := Ring.HasFiniteQuotients.of_module_finite A (integralClosure A E)
  have : IsDedekindDomain (integralClosure A E) := {}
  have h : {I : Ideal (integralClosure A E) | I.IsMaximal}.Finite :=
    (Set.finite_iUnion fun p : MaximalSpectrum A => Algebra.QuasiFinite.finite_primesOver (S := integralClosure A E) p.asIdeal).subset
      fun I (hI : I.IsMaximal) => Set.mem_iUnion.2 ⟨⟨I.under A, inferInstance⟩, hI.isPrime, ⟨rfl⟩⟩
  have : Finite {I : Ideal (integralClosure A E) // I.IsMaximal} := h.to_subtype
  exact ⟨Finite.of_equiv _ (MaximalSpectrum.equivSubtype _).symm, .of_finite_maximals h⟩

theorem finite_integralClosure_of_finiteType (k R E : Type) [Field k] [Finite k] [CommRing R] [Field E] [Algebra k R] [Algebra R E] [Algebra k E] [IsScalarTower k R E]
    [FaithfulSMul R E] [Algebra.FiniteType k R] [Algebra.EssFiniteType k E] [Algebra.IsAlgebraic R E] : Module.Finite R (integralClosure R E) := by
  have := (FaithfulSMul.algebraMap_injective R E).isDomain
  let _ := FractionRing.liftAlgebra R E
  have : Algebra.EssFiniteType R E := .of_comp k R E
  have : Algebra.EssFiniteType (FractionRing R) E := .of_comp R _ E
  have : Algebra.IsAlgebraic (FractionRing R) E := .extendScalars (IsFractionRing.injective R _)
  have : Module.Finite (FractionRing R) E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact Mv.fN_of k R E

theorem isLocalization_valuationSubring {C K : Type} [CommRing C] [IsDedekindDomain C] [Field K] [Algebra C K] [IsFractionRing C K] (O : ValuationSubring K)
    [Algebra C O] [IsScalarTower C O K] : IsLocalization ((IsUnit.submonoid O).comap (algebraMap C O)) O := by
  have inj : Function.Injective (algebraMap C O) := .of_comp (f := algebraMap O K) (by
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]; exact IsFractionRing.injective C K)
  refine (isLocalization_iff _ _).2 ⟨fun y => y.2, fun a => ?_, fun h => ⟨1, by rw [inj h]⟩⟩
  obtain ⟨n, d, hd, e⟩ := IsFractionRing.div_surjective (A := C) a.1
  have hd := nonZeroDivisors.ne_zero hd
  have d0 := (map_ne_zero_iff _ inj).2 hd
  have e : a * algebraMap C O d = algebraMap C O n := Subtype.ext (by
    show a.1 * algebraMap O K _ = algebraMap O K _
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← e,
      div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective C K)).2 hd)])
  let p := (IsLocalRing.maximalIdeal O).under C
  have hp : ∀ s, s ∉ p → IsUnit (algebraMap C O s) := fun s h => not_not.1 h
  by_cases h : p = ⊥
  · exact ⟨(n, ⟨d, hp d (by rw [h]; exact hd)⟩), e⟩
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C h (Localization.AtPrime p)
  obtain ⟨c, hc⟩ := ValuationRing.cond (algebraMap C (Localization.AtPrime p) n) (algebraMap C _ d)
  obtain ⟨⟨m, s⟩, hs⟩ := IsLocalization.surj p.primeCompl c
  have k : ∀ y z, algebraMap C (Localization.AtPrime p) y * c = algebraMap C _ z →
      algebraMap C O y * algebraMap C O m = algebraMap C O z * algebraMap C O s := fun y z h => by
    rw [← map_mul, ← map_mul]
    exact congrArg _ (IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors (by
      rw [map_mul, map_mul, ← h, mul_assoc, hs]))
  rcases hc with hc | hc
  · have : a * algebraMap C O m = algebraMap C O s := mul_left_cancel₀ d0 (by linear_combination k _ _ hc + algebraMap C O m * e)
    exact ⟨(s, ⟨m, isUnit_of_mul_isUnit_right (this ▸ hp s s.2)⟩), this⟩
  · exact ⟨(m, ⟨s, hp s s.2⟩), mul_left_cancel₀ d0 (by linear_combination algebraMap C O s * e - k _ _ hc)⟩

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] (E : Type) [Field E] [Algebra K E] [Algebra ka E] [IsScalarTower ka K E]
  [FiniteDimensional K E]

theorem exists_finset_span_integralClosure_of_regular (hF : (⊤ : IntermediateField ka K).FG) {u : K} (hu : Transcendental ka u)
    [Algebra.IsAlgebraic (IntermediateField.adjoin ka {u}) K] :
    ∃ T : Finset E, ∀ x : P ka K, u ∈ x.1 → ∀ y : E, IsIntegral x.1 y → y ∈ Submodule.span x.1 (T : Set E) := by
  let A := Algebra.adjoin ka {u}
  have : Algebra.IsAlgebraic A K := IntermediateField.isAlgebraic_adjoin_iff_top.1 ‹_›
  have : Algebra.IsAlgebraic A E := .trans A K E
  have := IntermediateField.fg_top_iff.1 hF
  have : Algebra.EssFiniteType ka E := .comp ka K E
  have : Algebra.FiniteType ka A := .adjoin_of_finite (Set.finite_singleton u)
  have : IsPrincipalIdealRing A := .of_surjective (Polynomial.algEquivOfTranscendental ka u hu).toRingHom (AlgEquiv.surjective _)
  have := finite_integralClosure_of_finiteType ka A K
  obtain ⟨T, hT⟩ : (Subalgebra.toSubmodule (integralClosure A E)).FG := Module.Finite.iff_fg.1 (finite_integralClosure_of_finiteType ka A E)
  obtain ⟨_, _⟩ := integralClosure_isFractionRing_isIntegrallyClosed A K
  have : IsNoetherianRing (integralClosure A K) := .of_finite A _
  have : IsDedekindDomain (integralClosure A K) := {}
  refine ⟨T, fun x hx y hy => ?_⟩
  have h1 : ∀ a ∈ A, a ∈ x.1 := fun a ha => Algebra.adjoin_induction (fun _ h => h ▸ hx) x.2.1 (fun _ _ _ _ => add_mem)
    (fun _ _ _ _ => mul_mem) ha
  let _ : Algebra A x.1 := (A.val.toRingHom.codRestrict x.1 fun a => h1 _ a.2).toAlgebra
  have : IsScalarTower A x.1 K := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A x.1 E := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra (integralClosure A K) x.1 := ((integralClosure A K).val.toRingHom.codRestrict x.1 fun a => by
    obtain ⟨z, h⟩ := (isIntegrallyClosed_iff K).1 inferInstance (IsIntegral.tower_top (A := x.1) a.2)
    exact show a.1 ∈ x.1 from (show z.1 = a.1 from h) ▸ z.2).toAlgebra
  have : IsScalarTower (integralClosure A K) x.1 K := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (integralClosure A K) x.1 E := .of_algebraMap_eq fun _ => rfl
  have := isLocalization_valuationSubring (C := integralClosure A K) x.1
  obtain ⟨m, hm⟩ := hy.exists_multiple_integral_of_isLocalization ((IsUnit.submonoid x.1).comap (algebraMap (integralClosure A K) x.1))
  have h2 : algebraMap _ x.1 m.1 • y ∈ Submodule.span x.1 (T : Set E) :=
    Submodule.span_subset_span A x.1 _ (hT.ge (isIntegral_trans (R := A) _ hm))
  exact (Submodule.smul_mem_iff_of_isUnit _ m.2).1 h2

theorem finite_integralClosure_place₂ (hF : B.IsFunField ka K) (x : P ka K) : Module.Finite x.1 (integralClosure x.1 E) := by
  have := PadicSections.H.place_isDiscreteValuationRing₂ hF x
  obtain ⟨u, h1, h2, h3⟩ : ∃ u, u ∈ x.1 ∧ Transcendental ka u ∧ Algebra.IsAlgebraic (IntermediateField.adjoin ka {u}) K := by
    obtain ⟨u, hu, h⟩ := hF.2.1
    rcases x.1.mem_or_inv_mem u with e | e
    · exact ⟨u, e, hu, h⟩
    · refine ⟨_, e, fun h => hu (IsAlgebraic.inv_iff.1 h), ?_⟩
      rwa [show IntermediateField.adjoin ka {u⁻¹} = IntermediateField.adjoin ka {u} from le_antisymm
        (IntermediateField.adjoin_simple_le_iff.2 (inv_mem (IntermediateField.mem_adjoin_simple_self _ _)))
        (IntermediateField.adjoin_simple_le_iff.2 (inv_mem_iff.1 (IntermediateField.mem_adjoin_simple_self _ _)))]
  obtain ⟨T, hT⟩ := exists_finset_span_integralClosure_of_regular E hF.1 h2
  exact Module.Finite.iff_fg.2 (Submodule.FG.of_le (S := Subalgebra.toSubmodule (integralClosure x.1 E)) ⟨T, rfl⟩ (hT x h1))
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
