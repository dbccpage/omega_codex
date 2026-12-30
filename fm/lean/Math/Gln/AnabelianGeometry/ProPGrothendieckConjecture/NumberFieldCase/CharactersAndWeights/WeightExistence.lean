import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CharactersAndWeights.FrobeniusData

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] {lg : ℂ_[p] → ℂ_[p]}
omit [Fact p.Prime] in
theorem map_om_eq_prod_normalizedFactors {A B : Type} [CommGroup A] [CommMonoid B] (f : A →* B) (d : Ideal (𝓞 K) → A) (I) : f (om d I) = ((UniqueFactorizationMonoid.normalizedFactors I).map (f ∘ d)).prod := by
  rw [om, map_multiset_prod, Multiset.map_map]
def padicIntToPadicComplex₆ (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
theorem norm_padicIntToPadicComplex₃ (a : ℤ_[p]) : ‖padicIntToPadicComplex₆ p a‖ = ‖a‖ := norm_algebraMap' ℂ_[p] (a : ℚ_[p])
theorem isometry_padicIntToPadicComplex : Isometry (padicIntToPadicComplex₆ p) := AddMonoidHomClass.isometry_of_norm _ norm_padicIntToPadicComplex₃
theorem existsUnique_isWeightVector (l : IsPadicLogOnNormOne lg) (ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative ℤ_[p]) (c : Continuous ψ) : ∃! a, IsWeightVector₂ p lg ψ a := by
  obtain ⟨d, hd⟩ := ((holdsFE K Ω).2 _ p ψ).2 fun q a b g m => places_lemma_seven_holds p K Ω ⊤ (ψ.comp (Subgroup.subtype _)) q (c.comp continuous_subtype_val) a b ⟨g, trivial⟩ m
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_eq_mul_self (-1 : Ω)
  let E := IntermediateField.adjoin K {i}
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral i)
  have : NumberField E := .of_module_finite K E
  have : IsTotallyComplex E := ⟨fun v => InfinitePlace.not_isReal_iff_isComplex.1 fun hv => by
    have h2 := congrArg (InfinitePlace.embedding_of_isReal hv) (show (-1 : E) = IntermediateField.AdjoinSimple.gen K i * IntermediateField.AdjoinSimple.gen K i from Subtype.ext hi)
    rw [map_neg, map_one, map_mul] at h2
    nlinarith [mul_self_nonneg (InfinitePlace.embedding_of_isReal hv (IntermediateField.AdjoinSimple.gen K i))]⟩
  have : IsAlgClosure E Ω := ⟨inferInstance, inferInstance⟩
  let j : Multiplicative ℤ_[p] →* Multiplicative ℂ_[p] := (padicIntToPadicComplex₆ p).toAddMonoidHom.toMultiplicative
  obtain ⟨n1, n2⟩ := holdsNF K Ω E _ p ψ d hd
  obtain ⟨d', r1, -, r3⟩ := reciprocity_lemma_two_holds p E Ω (j.comp (ψ.comp (rs E))) ⟨isOpen_univ, (isometry_padicIntToPadicComplex.continuous.comp (c.comp (continuous_rs₂ E))).continuousOn, fun g _ h _ => by simp,
    (⊥ : Subalgebra ℚ_[p] ℂ_[p]).toSubmodule, inferInstanceAs (FiniteDimensional ℚ_[p] (⊥ : Subalgebra ℚ_[p] ℂ_[p])), fun g _ => ⟨_, rfl⟩⟩
  have n0 : 0 < ‖(Module.finrank K E : ℂ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
  obtain ⟨a, h1, h2⟩ := padicLogInjectivity_holds p K lg (fun x => padicIntToPadicComplex₆ p (om d (Ideal.span {x})).toAdd) l (fun x y hx hy => by
    simp only [← Ideal.span_singleton_mul_span_singleton]
    rw [idealExtension_mul _ _ _ hx.1 hy.1, toAdd_mul, map_add]) fun ε e => by
      obtain ⟨M, hM⟩ := r3 _ (mul_pos n0 e)
      refine ⟨M + 1, fun x ⟨y, hy⟩ => lt_of_mul_lt_mul_left ?_ n0.le⟩
      replace hy := congrArg (algebraMap (𝓞 K) (𝓞 E)) hy
      simp only [map_sub, map_one, map_mul, map_pow, map_natCast] at hy
      have cp : IsNonzeroCoprimeIdeal p (Ideal.span {algebraMap (𝓞 K) (𝓞 E) x}) := (coprime_span_singleton_iff_norm_embedding_eq_one _).2 fun σ => ap_one σ _ (-((p : 𝓞 E) ^ M * algebraMap (𝓞 K) (𝓞 E) y)) (by linear_combination hy)
      have := hM _ cp fun w _ hw => .inr (by
        rw [hy, pow_succ, mul_assoc]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (by simpa using hw) M))
      have nm : Algebra.intNorm (𝓞 K) (𝓞 E) (algebraMap (𝓞 K) (𝓞 E) x) = x ^ Module.finrank K E :=
        RingOfIntegers.ext ((Algebra.algebraMap_intNorm (A := 𝓞 K) (K := K) (L := E) (B := 𝓞 E) _).trans ((Algebra.norm_algebraMap (x : K)).trans (by simp)))
      rw [frobeniusData_unique_of_coprime r1 (d' := j ∘ fun q => om d (Ideal.relNorm (𝓞 K) q)) (fun g q a b c => congrArg j (n1 g q a b c)) cp, om, ← map_om_eq_prod_normalizedFactors, n2 _ cp.1, Ideal.relNorm_singleton, nm, ← Ideal.span_singleton_pow, om,
        UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.map_nsmul, Multiset.prod_nsmul, map_pow, toAdd_pow, nsmul_eq_mul, norm_mul] at this
      exact this
  exact ⟨a, ⟨d, hd, h1⟩, fun b ⟨d', u, v⟩ => h2 b fun x m => by rw [← v x m, frobeniusData_unique_of_coprime hd u m]; rfl⟩
theorem exists_continuous_log_hom_padicInt_units (l : IsPadicLogOnNormOne lg) : ∃ f : ℤ_[p]ˣ →* Multiplicative ℤ_[p], Continuous f ∧ ∀ u, padicIntToPadicComplex₆ p (f u).toAdd = lg (padicIntToPadicComplex₆ p u) := by
  obtain ⟨l1, -, -, l3⟩ := (padic_log_existence p).2 lg l
  have hp : p.Prime := Fact.out
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have n (u : ℤ_[p]ˣ) : ‖padicIntToPadicComplex₆ p u‖ = 1 := (norm_padicIntToPadicComplex₃ _).trans (PadicInt.norm_units u)
  have : ∀ u : ℤ_[p]ˣ, ∃ a, padicIntToPadicComplex₆ p a = lg (padicIntToPadicComplex₆ p u) := fun u => by
    obtain ⟨a, e⟩ := l3 ⊥ _ inferInstance ⟨_, rfl⟩ (n u)
    refine ⟨⟨a, ?_⟩, e⟩
    have b : ‖padicIntToPadicComplex₆ p u ^ (p ^ 1 * (p - 1)) - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
      rw [← map_pow, ← map_one (padicIntToPadicComplex₆ p), ← map_sub, norm_padicIntToPadicComplex₃]
      exact (PadicInt.norm_le_pow_iff_mem_span_pow _ 2).2 (Ideal.mem_span_singleton.2 ((ru_eq_one_iff_and_mem_Ls_iff 1 (u ^ _)).1.1 (by rw [map_pow, ← Nat.totient_prime_pow_succ hp, ZMod.pow_totient])))
    have c := (norm_le_norm_sub_add _ _).trans (add_le_add ((norm_padicLog_sub_le_half l b).trans (div_le_div_of_nonneg_right b two_pos.le)) b)
    have d : ‖((p - 1 : ℕ) : ℂ_[p])‖ = 1 := by
      rw [Nat.cast_pred hp.pos, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using norm_prime_padicComplex_lt_one₄.ne)]
      simpa using norm_prime_padicComplex_lt_one₄.le
    rw [padicLog_pow_of_norm_eq_one₂ l (n u), Nat.cast_mul, norm_mul, norm_mul, d, pow_one, padicComplex_norm_prime₇, ← show algebraMap ℚ_[p] ℂ_[p] a = lg (padicIntToPadicComplex₆ p u) from e, norm_algebraMap', zpow_neg, zpow_two] at c
    field_simp at c
    nlinarith [norm_nonneg a]
  choose f e using this
  refine ⟨.mk' (fun u => ofAdd (f u)) fun u v => congrArg ofAdd (isometry_padicIntToPadicComplex.injective (by simp only [toAdd_ofAdd, map_add, e, Units.val_mul, map_mul, l.1 _ _ (n _) (n _)])), ?_, e⟩
  exact continuous_ofAdd.comp (isometry_padicIntToPadicComplex.isEmbedding.continuous_iff.2 ((l1.comp_continuous (isometry_padicIntToPadicComplex.continuous.comp Units.continuous_val) n).congr fun u => (e u).symm))
theorem weightsExistUnique_of_weightDataExists (_ck : ProPGrothendieck.NumberFieldCase₂.CharacterClosedLeCyclotomicKer) (_fr : ProPGrothendieck.NumberFieldCase₂.WeightDataExists) : ProPGrothendieck.NumberFieldCase₂.WeightsExistUnique := by
  intro p _ L N _ _ _ _ _ _ M lg _ l
  classical
  refine ⟨fun z c => by simpa only [IsWeightVector₂, frobeniusData_comp_restrictNormalHom_iff] using existsUnique_isWeightVector l (z.comp (AlgEquiv.restrictNormalHom M : (N ≃ₐ[L] N) →* _)) (c.comp (InfiniteGalois.restrictNormalHom_continuous M)), ?_⟩
  obtain ⟨f, c, e⟩ := exists_continuous_log_hom_padicInt_units l
  let D : Ideal (𝓞 L) → ℤ_[p]ˣ := fun q => if h : IsUnit (Ideal.absNorm q : ℤ_[p]) then h.unit else 1
  have fd : Fd p (cy p L N) D := fun g q a b c => Units.ext (by
    have := KummerCharacters₂.E.cyclotomic_frobenius_eq_absNorm₂ a b c
    simp only [D, dif_pos (this ▸ Units.isUnit _), IsUnit.unit_spec, this])
  refine ⟨f.comp (cy p L N), c.comp (cyclotomicCharacter.continuous p L N), f ∘ D, fun g q a b c => congrArg f (fd g q a b c), fun x m => ?_⟩
  have a : Units.coeHom _ (om D (Ideal.span {x})) = (Ideal.absNorm (Ideal.span {x}) : ℤ_[p]) := by
    conv_rhs => rw [← Ideal.prod_normalizedFactors_eq_self m.1, map_multiset_prod, Nat.cast_multiset_prod, Multiset.map_map]
    rw [map_om_eq_prod_normalizedFactors]
    refine congrArg _ (Multiset.map_congr rfl fun q hq => ?_)
    have h1 := UniqueFactorizationMonoid.prime_of_normalized_factor q hq
    have h3 : q.IsMaximal := (Ideal.isPrime_of_prime h1).isMaximal h1.ne_zero
    have h4 : (p : 𝓞 L) ∉ q := fun hp => h3.ne_top (top_le_iff.1 (m.2.ge.trans (sup_le (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq)) ((Ideal.span_singleton_le_iff_mem _).2 hp))))
    obtain ⟨w, u, rfl⟩ := gal_over L N q
    obtain ⟨g, v⟩ := exists_frobenius_of_isMaximal (K := L) w u
    exact (congrArg Units.val (fd g w u (by simpa using h4) v)).trans (KummerCharacters₂.E.cyclotomic_frobenius_eq_absNorm₂ u (by simpa using h4) v)
  have n := (coprime_span_singleton_iff_norm_embedding_eq_one x).1 m
  have b := Algebra.norm_eq_prod_embeddings ℚ ℂ_[p] (x : L)
  rw [← Algebra.coe_norm_int, eq_ratCast, Rat.cast_intCast, ← (RingHom.equivRatAlgHom _ _).prod_comp] at b
  replace b : _ = ∏ τ : L →+* ℂ_[p], τ x := b
  rw [om, ← map_om_eq_prod_normalizedFactors]
  refine (e _).trans ?_
  simp only [Pi.one_apply, one_mul, ← padicLog_prod l _ _ n, ← b]
  rw [show (om D _).1 = _ from a, map_natCast, Ideal.absNorm_span_singleton]
  have n1 : ‖((Algebra.norm ℤ x : ℤ) : ℂ_[p])‖ = 1 := by rw [b, norm_prod]; simp [n]
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 two_ne_zero) ?_
  rw [← padicLog_pow_of_norm_eq_one₂ l n1, ← padicLog_pow_of_norm_eq_one₂ l (by rw [← Int.cast_natCast, ← n1]; rcases Int.natAbs_eq (Algebra.norm ℤ x) with h | h <;> rw [h] <;> simp), ← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
end ProPGrothendieck.NumberFieldCase₂
