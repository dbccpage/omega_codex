import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.IntegralClosureSpan
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange

theorem isPrincipalIdealRing_finite_maximals_finite_quotients {R B E : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Ring.HasFiniteQuotients R] [Finite (MaximalSpectrum R)]
    [Field E] [Algebra R E] [IsFractionRing R E] [CommRing B] [Algebra B E] [FaithfulSMul B E] (f : R →+* B)
    (hf : ∀ r, algebraMap B E (f r) = algebraMap R E r) :
    IsPrincipalIdealRing B ∧ Finite (MaximalSpectrum B) ∧ Ring.HasFiniteQuotients B := by
  have h1 : ∀ y : B, ∃ r b v, f b * v = 1 ∧ y * f b = f r := fun y => by
    obtain ⟨r, b, h, e⟩ := IsFractionRing.exists_reduced_fraction (A := R) (algebraMap B E y)
    obtain ⟨p, q, h⟩ := h.isCoprime
    have e : y * f b = f r := FaithfulSMul.algebraMap_injective B E (by rw [map_mul, hf, hf, ← e, IsLocalization.mk'_spec])
    have := congrArg f h
    simp only [map_add, map_mul, map_one] at this
    exact ⟨r, b, f p * y + f q, by linear_combination this + f p * e, e⟩
  have h2 : ∀ I : Ideal B, (I.comap f).map f = I := fun I => le_antisymm Ideal.map_comap_le fun y hy => by
    obtain ⟨r, b, v, e, e'⟩ := h1 y
    have : f r * v ∈ (I.comap f).map f := Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f (show f r ∈ I from e' ▸ I.mul_mem_right _ hy))
    rwa [← e', mul_assoc, e, mul_one] at this
  refine ⟨⟨fun I => ?_⟩, ?_, ⟨fun {I} hI => ?_⟩⟩
  · obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (I.comap f)).principal
    exact ⟨f a, by rw [← h2 I, ha]; simp [Ideal.map_span]⟩
  · refine Set.finite_univ_iff.1 (Set.Finite.of_finite_image (f := fun p : MaximalSpectrum B => p.asIdeal.comap f)
      (((Set.finite_range MaximalSpectrum.asIdeal).insert ⊥).subset ?_) fun p _ q _ e => MaximalSpectrum.ext ?_)
    · rintro _ ⟨p, -, rfl⟩
      have := p.2.isPrime
      exact or_iff_not_imp_left.2 fun h => ⟨⟨_, Ring.DimensionLEOne.maximalOfPrime h (Ideal.comap_isPrime f _)⟩, rfl⟩
    · rw [← h2 p.1, ← h2 q.1]; exact congrArg _ e
  · have : Finite (R ⧸ I.comap f) := Ring.HasFiniteQuotients.finiteQuotient fun e => hI (by rw [← h2 I, e, Ideal.map_bot])
    have inj := Ideal.quotientMap_injective (I := I) (f := f)
    refine Finite.of_surjective (Ideal.quotientMap I f le_rfl) fun y => ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, b, v, e, e'⟩ := h1 y
    have u : IsUnit (Ideal.quotientMap I f le_rfl (Ideal.Quotient.mk _ b)) := (IsUnit.of_mul_eq_one _ e).map (Ideal.Quotient.mk I)
    obtain ⟨z, hz⟩ := Finite.surjective_of_injective (f := fun z => Ideal.Quotient.mk (I.comap f) b * z)
      (fun p q h => inj (u.mul_left_cancel (by rw [← map_mul, ← map_mul]; exact congrArg _ h))) (Ideal.Quotient.mk _ r)
    refine ⟨z, u.mul_left_cancel ?_⟩
    rw [← map_mul, show _ * z = _ from hz, Ideal.quotientMap_mk, Ideal.quotientMap_mk, ← map_mul, mul_comm, e']

theorem exists_common_denominator_integralClosure (A E : Type) [CommRing A] [IsDomain A] [Field E] [Algebra A E] [IsFractionRing A E] [h : Module.Finite A (integralClosure A E)] :
    ∃ d : A, d ≠ 0 ∧ ∀ y : E, IsIntegral A y → ∃ a, algebraMap A E a = d • y := by
  obtain ⟨d, h1, h2⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors A)
    (Module.Finite.iff_fg.1 h : (Subalgebra.toSubmodule (integralClosure A E)).FG)
  exact ⟨d, nonZeroDivisors.ne_zero h1, h2⟩

theorem integralClosure_semilocal_isPrincipalIdealRing {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] (E : Type) [Field E] [Algebra K E] [Algebra ka E]
    [IsScalarTower ka K E] [FiniteDimensional K E] (hF : B.IsFunField ka K) (x : P ka K) : IsFractionRing (integralClosure x.1 E) E ∧
    Finite (MaximalSpectrum (integralClosure x.1 E)) ∧ IsPrincipalIdealRing (integralClosure x.1 E) := by
  have := finite_integralClosure_place₂ E hF x
  have := hasFiniteQuotients_placeRing hF x
  have : Algebra.IsAlgebraic x.1 K := IsLocalization.isAlgebraic K (nonZeroDivisors x.1)
  have : Algebra.IsAlgebraic x.1 E := .trans x.1 K E
  exact ⟨(integralClosure_isFractionRing_isIntegrallyClosed _ _).1, integralClosure_semilocal_and_principal _ _⟩

theorem constantExtensionRegularElements_holds : AdjoinRingOverPlace := by
  intro ka K E _ _ _ _ _ _ _ _ _ x A hF hA ht
  have fin := finite_integralClosure_place₂ E hF x
  have := hasFiniteQuotients_placeRing hF x
  have := Ring.HasFiniteQuotients.of_module_finite x.1 (integralClosure x.1 E)
  obtain ⟨_, _, _⟩ := integralClosure_semilocal_isPrincipalIdealRing E hF x
  have fr : IsFractionRing A E := IsFractionRing.of_field A E fun y => by
    have : y ∈ Subfield.closure (A : Set E) := by
      have hy : y ∈ Algebra.adjoin K (A : Set E) := ht ▸ trivial
      refine Algebra.adjoin_induction (fun _ h => Subfield.subset_closure h) (fun a => ?_) (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) hy
      rcases x.1.mem_or_inv_mem a with h | h
      · exact Subfield.subset_closure (hA a h)
      · exact inv_mem_iff.1 (map_inv₀ (algebraMap K E) a ▸ Subfield.subset_closure (hA _ h))
    obtain ⟨p, hp, q, hq, rfl⟩ := Subfield.mem_closure_iff.1 this
    have e : Subring.closure (A : Set E) = A.toSubring := Subring.closure_eq A.toSubring
    exact ⟨⟨p, e.le hp⟩, ⟨q, e.le hq⟩, rfl⟩
  let _ : Algebra x.1 A := ((algebraMap x.1 E).codRestrict A fun a => hA _ a.2).toAlgebra
  have : IsScalarTower x.1 A E := .of_algebraMap_eq fun _ => rfl
  obtain ⟨T, hT⟩ : (Subalgebra.toSubmodule (integralClosure x.1 E)).FG := Module.Finite.iff_fg.1 fin
  have hi : ∀ y ∈ (T : Set E), IsIntegral A y := fun y h => IsIntegral.tower_top (R := x.1) (hT.le (Submodule.subset_span h))
  obtain ⟨p1, p2, p3⟩ := isPrincipalIdealRing_finite_maximals_finite_quotients (E := E) ((integralClosure x.1 E).val.toRingHom.codRestrict (Algebra.adjoin A (T : Set E)) fun y =>
    Algebra.span_le_adjoin A _ (Submodule.span_subset_span x.1 A _ (hT.ge y.2))) fun _ => rfl
  have p4 := Algebra.finite_adjoin_of_finite_of_isIntegral T.finite_toSet hi
  have e : Algebra.adjoin A (T : Set E) = integralClosure A E := le_antisymm (Algebra.adjoin_le hi) fun y h => by
    obtain ⟨z, rfl⟩ := (isIntegrallyClosed_iff (R := Algebra.adjoin A (T : Set E)) E).1 inferInstance (IsIntegral.tower_top (R := A) h)
    exact z.2
  rw [e] at p1 p2 p3 p4
  have inj : Function.Injective (algebraMap A (integralClosure A E)) := fun a b h => Subtype.ext (congrArg (fun z : integralClosure A E => z.1) h)
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  refine ⟨⟨Finite.of_surjective (fun p : MaximalSpectrum (integralClosure A E) => ⟨p.asIdeal.under A, inferInstance⟩) fun p => ?_, fr,
    fun c hc => ?_⟩, p4, p1⟩
  · obtain ⟨q, h1, h2⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := integralClosure A E) p.asIdeal
    exact ⟨⟨q, h1⟩, MaximalSpectrum.ext h2.over.symm⟩
  · obtain ⟨d, d0, hd⟩ := exists_common_denominator_integralClosure A E
    let I := Ideal.span {algebraMap A (integralClosure A E) (c * d)}
    have : Finite (_ ⧸ I) := p3.1 (by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact (map_ne_zero_iff _ inj).2 (mul_ne_zero hc d0))
    have := Finite.of_injective _ (Ideal.quotientMap_injective (I := I) (f := algebraMap A _))
    refine Finite.of_surjective _ (Ideal.Quotient.factor_surjective (show I.comap (algebraMap A _) ≤ _ from fun a ha => ?_))
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 ha
    obtain ⟨w, hw⟩ := hd _ z.2
    exact Ideal.mem_span_singleton.2 ⟨w, Subtype.ext ((congrArg Subtype.val hz).trans ((mul_assoc c.1 d.1 z.1).trans (congrArg (c.1 * ·) hw.symm)))⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
