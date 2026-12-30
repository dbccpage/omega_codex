import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors

private theorem valuation_under_pow_card_inertia₂ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (w : HeightOneSpectrum (𝓞 L)) (x : F) :
    (w.under (𝓞 F)).valuation F x ^ Nat.card (w.asIdeal.inertia (L ≃ₐ[F] L)) = w.valuation L (algebraMap F L x) := by
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have := w.isMaximal
  have := (w.under (𝓞 F)).isMaximal
  rw [← valuation_liesOver L (w.under (𝓞 F)) w x, Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[F] L) (w.under (𝓞 F)).asIdeal w.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal (L ≃ₐ[F] L),
    Ideal.ramificationIdx'_eq_ramificationIdx _ _ (w.under (𝓞 F)).ne_bot]

theorem exists_mul_eq_notMem_of_valuation_eq_one {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (z : L) (hz : w.valuation L z = 1) :
    ∃ r s : 𝓞 L, r ∉ w.asIdeal ∧ s ∉ w.asIdeal ∧ z * s = r := by
  obtain ⟨n, d, h⟩ := exists_primeCompl_mul_eq_of_integer w z hz.le
  refine ⟨n, d, ?_, d.2, h⟩
  have := congrArg (w.valuation L) h
  rw [map_mul, hz, one_mul, valuation_of_algebraMap, valuation_of_algebraMap, (w.intValuation_eq_one_iff_mem_primeCompl d).2 d.2] at this
  exact (w.intValuation_eq_one_iff_mem_primeCompl n).1 this.symm

private theorem exists_mul_eq_algebraMap_mul_of_inertia_fixed_finite (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (w : HeightOneSpectrum (𝓞 L)) (b : L) (hb : b ≠ 0) (h : ∀ g ∈ w.asIdeal.inertia (L ≃ₐ[F] L), g b = b) :
    ∃ (d : F) (r s : 𝓞 L), r ∉ w.asIdeal ∧ s ∉ w.asIdeal ∧ b * s = algebraMap F L d * r := by
  let T := IntermediateField.fixedField (w.asIdeal.inertia (L ≃ₐ[F] L))
  have hbT : b ∈ T := fun g => h g.1 g.2
  have h1 := valuation_under_pow_card_inertia₂ T L w ⟨b, hbT⟩
  have h2 : w.asIdeal.inertia (L ≃ₐ[T] L) = ⊤ := by
    rw [eq_top_iff]
    intro g _ x
    have : g.restrictScalars F ∈ w.asIdeal.inertia (L ≃ₐ[F] L) := by
      rw [← IntermediateField.fixingSubgroup_fixedField (w.asIdeal.inertia (L ≃ₐ[F] L)), IntermediateField.mem_fixingSubgroup_iff]
      exact fun y hy => g.commutes ⟨y, hy⟩
    exact this x
  rw [h2, Subgroup.card_top, IsGalois.card_aut_eq_finrank, IntermediateField.finrank_fixedField_eq_card] at h1
  obtain ⟨d, hd⟩ := (w.under (𝓞 F)).valuation_surjective F ((w.under (𝓞 T)).valuation T ⟨b, hbT⟩)
  have h3 := valuation_under_pow_card_inertia₂ F L w d
  rw [hd, h1] at h3
  change w.valuation L b = _ at h3
  have h4 : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  have h5 : algebraMap F L d ≠ 0 := (Valuation.ne_zero_iff _).1 (h3 ▸ h4)
  obtain ⟨r, s, a1, a2, a3⟩ := exists_mul_eq_notMem_of_valuation_eq_one w (b / algebraMap F L d) (by rw [map_div₀, ← h3, div_self h4])
  refine ⟨d, r, s, a1, a2, ?_⟩
  rw [← a3]
  field_simp

private theorem isPrincipal_pow_classNumber₂ (F : Type) [Field F] [NumberField F] (I : (Ideal (𝓞 F))⁰) : (I.1 ^ classNumber F).IsPrincipal := by
  have h : ClassGroup.mk0 (I ^ classNumber F) = 1 := by
    rw [map_pow]
    exact pow_card_eq_one
  rw [← SubmonoidClass.coe_pow]
  exact (ClassGroup.mk0_eq_one_iff (I ^ classNumber F).2).1 h

variable (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

theorem exists_heightOneSpectrum_eq_comap (q : Ideal (𝓞 Ω)) (hq : q.IsMaximal) : ∃ v : HeightOneSpectrum (𝓞 F), v.asIdeal = q.comap (algebraMap (𝓞 F) (𝓞 Ω)) := by
  have : (q.comap (algebraMap (𝓞 F) (𝓞 Ω))).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
  exact ⟨⟨_, this.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField this (RingOfIntegers.not_isField F)⟩, rfl⟩

theorem exists_finite_galois_intermediateField_mem (b : Ω) : ∃ L : IntermediateField F Ω, FiniteDimensional F L ∧ IsGalois F L ∧ b ∈ L :=
  ⟨(FiniteGaloisIntermediateField.adjoin F {b}).toIntermediateField, inferInstance, inferInstance,
    FiniteGaloisIntermediateField.subset_adjoin F {b} rfl⟩

private theorem exists_mul_eq_algebraMap_mul_of_inertia_fixed (hIS : FiniteSubextensionProperty) (q : Ideal (𝓞 Ω)) (hq : q.IsMaximal) (b : Ω) (hb : b ≠ 0) (h : ∀ g ∈ q.inertia (Ω ≃ₐ[F] Ω), g b = b) :
    ∃ (d : F) (r s : 𝓞 Ω), r ∉ q ∧ s ∉ q ∧ b * s = algebraMap F Ω d * r := by
  obtain ⟨L, _, _, hL⟩ := exists_finite_galois_intermediateField_mem F Ω b
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : NumberField L := NumberField.of_module_finite F L
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨w, hw⟩ := exists_heightOneSpectrum_eq_comap L Ω q hq
  obtain ⟨d, r, s, a1, a2, a3⟩ := exists_mul_eq_algebraMap_mul_of_inertia_fixed_finite F L w ⟨b, hL⟩ (fun e => hb (congrArg Subtype.val e)) fun g hg => by
    rw [hw, ← hIS F Ω L q hq] at hg
    obtain ⟨g, hg, rfl⟩ := hg
    exact Subtype.ext ((AlgEquiv.restrictNormal_commutes g L ⟨b, hL⟩).trans (h g hg))
  rw [hw] at a1 a2
  exact ⟨d, _, _, a1, a2, congrArg Subtype.val a3⟩

private theorem exists_pow_classNumber_eq_algebraMap_mul_unit (N : ℕ) (hN : 0 < N) (b : 𝓞 Ω) (hb : b ≠ 0) (u : F) (hu : (b : Ω) ^ N = algebraMap F Ω u)
    (h : ∀ q : Ideal (𝓞 Ω), q.IsMaximal → ∃ (d : F) (r s : 𝓞 Ω), r ∉ q ∧ s ∉ q ∧ (b : Ω) * s = algebraMap F Ω d * r) :
    ∃ (d : F) (ε : (𝓞 Ω)ˣ), (b : Ω) ^ classNumber F = algebraMap F Ω d * ((ε : 𝓞 Ω) : Ω) := by
  have hb' : (b : Ω) ≠ 0 := fun e => hb (RingOfIntegers.ext e)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have hc : ∀ a : 𝓞 F, ((algebraMap (𝓞 F) (𝓞 Ω) a : 𝓞 Ω) : Ω) = algebraMap F Ω a := fun _ => rfl
  let I := (Ideal.span {b}).comap (algebraMap (𝓞 F) (𝓞 Ω))
  have hI : I.map (algebraMap (𝓞 F) (𝓞 Ω)) = Ideal.span {b} := by
    refine le_antisymm Ideal.map_comap_le ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    by_contra hn
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal ((I.map (algebraMap (𝓞 F) (𝓞 Ω))).colon {b}) fun e => hn (by
      have : (1 : 𝓞 Ω) ∈ (I.map (algebraMap (𝓞 F) (𝓞 Ω))).colon {b} := e ▸ Submodule.mem_top
      simpa using this)
    obtain ⟨d, r, s, a1, a2, a3⟩ := h q hq
    obtain ⟨v, hv⟩ := exists_heightOneSpectrum_eq_comap F Ω q hq
    have hz : algebraMap F Ω (d ^ N / u) = (algebraMap F Ω d / b) ^ N := by rw [map_div₀, map_pow, div_pow, hu]
    have hr : algebraMap F Ω d / b * r = s := by field_simp; rw [← a3]
    obtain ⟨t, n, ht, htn⟩ : ∃ t n : 𝓞 F, algebraMap _ (𝓞 Ω) t ∉ q ∧ d ^ N / u * t = n := by
      obtain ⟨n, t, e | e⟩ := exists_primeCompl_mul_eq_or_mul_eq v (d ^ N / u)
      · exact ⟨t, n, fun k => t.2 (hv.ge k), e⟩
      · refine ⟨n, t, fun k => ?_, e⟩
        have e2 : algebraMap _ (𝓞 Ω) (t : 𝓞 F) * r ^ N = s ^ N * algebraMap _ (𝓞 Ω) n := by
          apply RingOfIntegers.ext
          have := congrArg (algebraMap F Ω) e
          rw [map_mul, hz] at this
          simp only [map_mul, map_pow]
          change algebraMap F Ω (algebraMap _ F (t : 𝓞 F)) * (r : Ω) ^ N = (s : Ω) ^ N * algebraMap F Ω (algebraMap _ F n)
          rw [← this, ← hr]
          ring
        rcases hq.isPrime.mem_or_mem (e2 ▸ q.mul_mem_left _ k) with k | k
        · exact t.2 (hv.ge k)
        · exact a1 (hq.isPrime.mem_of_pow_mem _ k)
    have i1 : IsIntegral ℤ (algebraMap F Ω t * (algebraMap F Ω d / b)) := by
      refine IsIntegral.of_pow hN ?_
      obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      rw [mul_pow, ← hz, pow_succ, mul_assoc, ← map_mul, mul_comm (t : F), htn]
      exact ((algebraMap (𝓞 F) (𝓞 Ω) t).isIntegral_coe.pow M).mul (algebraMap (𝓞 F) (𝓞 Ω) n).isIntegral_coe
    have e1 : algebraMap F Ω t * (algebraMap F Ω d / b) * b = algebraMap F Ω (t * d) := by rw [map_mul]; field_simp
    have i2 : IsIntegral ℤ ((t : F) * d) := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap F Ω).injective).1 (e1 ▸ i1.mul b.isIntegral_coe)
    have m1 : (⟨_, i2⟩ : 𝓞 F) ∈ I := Ideal.mem_span_singleton'.2 ⟨⟨_, i1⟩, RingOfIntegers.ext e1⟩
    have m2 : s * algebraMap _ (𝓞 Ω) t ∈ q := hle (by
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      convert Ideal.mul_mem_right r _ (Ideal.mem_map_of_mem (algebraMap (𝓞 F) (𝓞 Ω)) m1) using 1
      apply RingOfIntegers.ext
      change (s : Ω) * algebraMap F Ω t * b = algebraMap F Ω (t * d) * r
      rw [map_mul, mul_assoc (algebraMap F Ω t), ← a3]
      ring)
    exact (hq.isPrime.mem_or_mem m2).elim a2 ht
  have hI0 : I ∈ (Ideal (𝓞 F))⁰ := mem_nonZeroDivisors_of_ne_zero fun e => by
    rw [e, Ideal.zero_eq_bot, Ideal.map_bot] at hI
    exact hb (Ideal.span_singleton_eq_bot.1 hI.symm)
  obtain ⟨d, hd⟩ := isPrincipal_pow_classNumber₂ F ⟨I, hI0⟩
  change I ^ classNumber F = _ at hd
  have := congrArg (Ideal.map (algebraMap (𝓞 F) (𝓞 Ω))) hd
  rw [Ideal.map_pow, hI, Ideal.span_singleton_pow, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton, eq_comm,
    Ideal.span_singleton_eq_span_singleton] at this
  obtain ⟨ε, hε⟩ := this
  exact ⟨d, ε, by
    have := (congrArg (algebraMap (𝓞 Ω) Ω) hε).symm
    rw [map_pow, map_mul] at this
    exact this⟩

theorem place_below_maximal_ideal_of_lemmas : FiniteSubextensionProperty → NumberSubfieldProperty := by
  intro hIS K Ω _ _ _ _ _ F _ N b hN hb hF h
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : IsAlgClosure F Ω := ⟨inferInstance, inferInstance⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
  have hal : IsAlgebraic ℤ b := (IsFractionRing.isAlgebraic_iff ℤ ℚ Ω).2 (Algebra.IsAlgebraic.isAlgebraic b)
  obtain ⟨m, hm, hi⟩ := hal.exists_integral_multiple
  have hm' : (m : Ω) ≠ 0 := by exact_mod_cast hm
  rw [zsmul_eq_mul] at hi
  obtain ⟨d, ε, e⟩ := exists_pow_classNumber_eq_algebraMap_mul_unit F Ω N hN ⟨_, hi⟩ (fun e => mul_ne_zero hm' hb (congrArg (fun x : 𝓞 Ω => (x : Ω)) e)) ((m : F) ^ N * ⟨_, hF⟩)
    (by change ((m : Ω) * b) ^ N = _; simp [mul_pow]) fun q hq => by
      obtain ⟨d, r, s, a1, a2, a3⟩ : ∃ (d : F) (r s : 𝓞 Ω), r ∉ q ∧ s ∉ q ∧ b * s = algebraMap F Ω d * r := by
        rcases h q hq with k | ⟨r, s, a1, a2, a3⟩
        · exact exists_mul_eq_algebraMap_mul_of_inertia_fixed F Ω hIS q hq b hb fun g hg => k (g.restrictScalars K)
            ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => g.commutes ⟨y, hy⟩) fun x => hg x
        · exact ⟨1, r, s, a1, a2, by simpa using a3⟩
      refine ⟨m * d, r, s, a1, a2, ?_⟩
      change (m : Ω) * b * s = _
      rw [mul_assoc, a3, map_mul, map_intCast, mul_assoc]
  refine ⟨d / (m : F) ^ classNumber F, ε, ?_⟩
  change ((m : Ω) * b) ^ _ = (d : Ω) * _ at e
  push_cast
  rw [div_mul_eq_mul_div, ← e, mul_pow]
  field_simp
end ProPGrothendieck.MeasureValuedCocycles
