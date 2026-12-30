import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Chebotarev.GeometricTransitivity
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.IntegralClosureSpan
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PolarDivisor
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ChebotarevCoordinateRing
open HE ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
theorem ring (hF : B.IsFunField ka K) {u : K} (hu : Transcendental ka u) : ∃ (m : ℕ) (t : Fin m → K), u ∈ Algebra.adjoin ka (Set.range t) ∧ ∀ V : ValuationSubring K, u ∈ V →
    (∀ i, t i ∈ V) ∧ ∀ a ∈ V, ∃ b ∈ Algebra.adjoin ka (Set.range t), ∃ c ∈ Algebra.adjoin ka (Set.range t), V.valuation c = 1 ∧ a * c = b := by
  let A := Algebra.adjoin ka {u}
  have : Algebra.IsAlgebraic A K := IntermediateField.isAlgebraic_adjoin_iff_top.1 (PadicSections.V.CPDeg1_alg hF hu)
  have := IntermediateField.fg_top_iff.1 hF.1
  have : Algebra.FiniteType ka A := .adjoin_of_finite (Set.finite_singleton u)
  have : IsPrincipalIdealRing A := .of_surjective (Polynomial.algEquivOfTranscendental ka u hu).toRingHom (AlgEquiv.surjective _)
  have := finite_integralClosure_of_finiteType ka A K
  obtain ⟨_, _⟩ := integralClosure_isFractionRing_isIntegrallyClosed A K
  have : IsNoetherianRing (integralClosure A K) := .of_finite A _
  have : IsDedekindDomain (integralClosure A K) := {}
  have ft : Algebra.FiniteType ka (integralClosure A K) := .trans (S := A) inferInstance inferInstance
  have : Algebra.FiniteType ka ((integralClosure A K).restrictScalars ka) := ft.equiv (AlgEquiv.ofRingEquiv (f := RingEquiv.refl _) fun _ => rfl)
  obtain ⟨T, hT⟩ := (Subalgebra.fg_iff_finiteType _).2 this
  have e : Set.range (fun i => (T.equivFin.symm i).1) = T := by rw [← Function.comp_def, T.equivFin.symm.surjective.range_comp]; simp
  refine ⟨_, fun i => (T.equivFin.symm i).1, ?_, fun V hx => ?_⟩ <;> rw [e, hT]
  · exact isIntegral_algebraMap (R := A) (x := ⟨u, Algebra.self_mem_adjoin_singleton _ _⟩)
  have h1 : ∀ a ∈ A, a ∈ V := fun a ha => Algebra.adjoin_induction (fun _ h => h ▸ hx) (CapGL1AConvA.const_mem V) (fun _ _ _ _ => add_mem)
    (fun _ _ _ _ => mul_mem) ha
  let _ : Algebra A V := (A.val.toRingHom.codRestrict V fun a => h1 _ a.2).toAlgebra
  have : IsScalarTower A V K := .of_algebraMap_eq fun _ => rfl
  have h2 : ∀ a : integralClosure A K, a.1 ∈ V := fun a => by
    obtain ⟨z, h⟩ := (isIntegrallyClosed_iff K).1 inferInstance (IsIntegral.tower_top (A := V) a.2)
    exact (show z.1 = a.1 from h) ▸ z.2
  let _ : Algebra (integralClosure A K) V := ((integralClosure A K).val.toRingHom.codRestrict V h2).toAlgebra
  have : IsScalarTower (integralClosure A K) V K := .of_algebraMap_eq fun _ => rfl
  have := isLocalization_valuationSubring (C := integralClosure A K) V
  refine ⟨fun i => h2 ⟨_, hT.le (Algebra.subset_adjoin (T.equivFin.symm i).2)⟩, fun a ha => ?_⟩
  obtain ⟨⟨b, c⟩, h⟩ := IsLocalization.surj ((IsUnit.submonoid V).comap (algebraMap (integralClosure A K) V)) (⟨a, ha⟩ : V)
  exact ⟨b, b.2, c.1, c.1.2, (V.valuation_eq_one_iff _).1 c.2, congrArg Subtype.val h⟩
end PadicSections.G.FunctionFieldLanglands.ChebotarevCoordinateRing
open PadicSections.G.HE PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange in
theorem PadicSections.G.FunctionFieldLanglands.hCh_holds : PadicSections.G.FunctionFieldLanglands.HCh := by
  rintro ka K _ _ _ _ S hF hS ⟨V₀, v1, v2⟩
  obtain ⟨u, hu⟩ := exists_poles_exactly_on_finset hF (hS.preimage (f := fun x : P ka K => x.1) Subtype.val_injective.injOn).toFinset
  simp only [Set.Finite.mem_toFinset, Set.mem_preimage] at hu
  obtain ⟨m, t, a, b⟩ := ChebotarevCoordinateRing.ring hF (u := u) fun e => by
    obtain ⟨c, rfl⟩ := hF.2.2 u e
    exact (hu (IsCompactTestForm.pl ka V₀ v2)).1 (CapGL1AConvA.const_mem _ c) v1
  have := Fintype.ofFinite ka
  obtain ⟨p, _, f, hp, hf⟩ := FiniteField.card' ka
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have := Fact.mk hp
  refine ⟨⟨p, f, m, t⟩, hp, by rw [Nat.card_eq_fintype_card, hf], ‹_›, hF, hS, fun V hV => b V ?_, fun s s' z hs hs' => ?_⟩
  · by_cases e : V = ⊤
    · exact e ▸ trivial
    · exact (hu (IsCompactTestForm.pl ka V e)).2 hV
  · choose n n1 n2 using fun i => (hs.2 i).1
    refine GeometricTransitivity.geo (ka := ka) (C := ⟨p, f, m, t⟩) (j := f * ∏ i, n i) (fun V hV => (b V ?_).2) (Nat.mul_pos f.pos (Finset.prod_pos fun i _ => n1 i)) (fun i => ?_) (fun c => ?_) hs hs'
    · rw [Algebra.adjoin_range_eq_range_aeval] at a
      obtain ⟨W, rfl⟩ := a
      exact IsCompactTestForm.ev_mem t V hV W
    · obtain ⟨k, e⟩ := (Finset.dvd_prod_of_mem n (Finset.mem_univ i)).mul_left f
      rw [e]; simpa using AutomorphismDegreeMod.pow_iter p (n2 i) k 0
    · rw [← map_pow, pow_mul, ← hf, FiniteField.pow_card_pow]
