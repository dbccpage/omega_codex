import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.DecompositionGroupSurjectivity.IndexPrimeInertia

namespace AbsoluteGrothendieck.ThricePuncturedLine
open NumberField
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)

theorem exists_prime_ideal_mem_iff_nonunits {L Ω : Type} [Field L] [NumberField L] [Field Ω] (j : L →+* Ω) (O : ValuationSubring Ω) :
    (∀ x : 𝓞 L, j x ∈ O) ∧ ∃ P : Ideal (𝓞 L), P.IsPrime ∧ ∀ x : 𝓞 L, x ∈ P ↔ j x ∈ O.nonunits := by
  have h1 : ∀ x : 𝓞 L, j x ∈ O := fun x => by
    have h2 : IsIntegral ℤ (j x) := (RingOfIntegers.isIntegral_coe x).map_of_comp_eq (RingHom.id ℤ) j
      (Subsingleton.elim _ _)
    have h3 : IsIntegral O (j x) := h2.tower_top
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := Ω)).1 h3
    rw [← hy]; exact y.2
  let g : 𝓞 L →+* O := (j.comp (algebraMap (𝓞 L) L)).codRestrict O h1
  exact ⟨h1, (IsLocalRing.maximalIdeal O).comap g, inferInstance, fun x =>
    (ValuationSubring.coe_mem_nonunits_iff (A := O) (a := g x)).symm⟩

theorem mem_valuationSubring_of_same_prime {L Ω : Type} [Field L] [NumberField L] [Field Ω] (j : L →+* Ω) {P : Ideal (𝓞 L)} (hP : P.IsPrime)
    (h0 : P ≠ ⊥) {O O' : ValuationSubring Ω} (h : ∀ x : 𝓞 L, x ∈ P ↔ j x ∈ O.nonunits)
    (h' : ∀ x : 𝓞 L, x ∈ P ↔ j x ∈ O'.nonunits) {z : L} (hz : j z ∈ O) : j z ∈ O' := by
  have eq : ∀ O : ValuationSubring Ω, (∀ x : 𝓞 L, x ∈ P ↔ j x ∈ O.nonunits) → ∀ x : 𝓞 L, x ∉ P →
      O.valuation (j x) = 1 := fun O h x hx => ((O.valuation_le_one_iff _).2 ((exists_prime_ideal_mem_iff_nonunits j O).1 x)).eq_or_lt.resolve_right
    fun h1 => hx ((h x).2 (O.mem_nonunits_iff.2 h1))
  have key : ∃ a b : 𝓞 L, b ∉ P ∧ z * b = a := by
    obtain ⟨n, d, e | e⟩ := IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq
      (⟨P, hP, h0⟩ : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) z
    · exact ⟨n, d, d.2, e⟩
    · refine ⟨d, n, fun hn => ?_, e⟩
      have h3 := congrArg (fun w : L => O.valuation (j w)) e
      simp only [map_mul] at h3
      have h4 := mul_lt_one_of_nonneg_of_lt_one_right ((O.valuation_le_one_iff _).2 hz) zero_le
        (O.mem_nonunits_iff.1 ((h n).1 hn))
      exact h4.ne (h3.trans (eq O h d d.2))
  obtain ⟨a, b, hb, hab⟩ := key
  have h3 := congrArg (fun w : L => O'.valuation (j w)) hab
  simp only [map_mul] at h3
  rw [eq O' h' b hb, mul_one] at h3
  rw [← O'.valuation_le_one_iff, h3, O'.valuation_le_one_iff]
  exact (exists_prime_ideal_mem_iff_nonunits j O').1 a

theorem places_over_prime_conj_cyclotomic (l : ℕ) [hl : Fact l.Prime] : on_Uni l := by
  intro O O' hO hO'
  obtain ⟨K, _, hK, hH⟩ := on_K l
  let j : K →+* Kb ℚ := algebraMap K (Kb ℚ)
  have one : ∀ O : ValuationSubring (Kb ℚ), (l : Kb ℚ) ∈ O.nonunits → ∀ x : 𝓞 K,
      x ∈ Ideal.span {hK.zeta_spec.toInteger - 1} ↔ j x ∈ O.nonunits := fun O hO => by
    obtain ⟨-, P, hP, h⟩ := exists_prime_ideal_mem_iff_nonunits j O
    have : P.LiesOver (Ideal.span {(l : ℤ)}) := by
      rw [Ideal.liesOver_iff]
      refine Ideal.IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime l) Ideal.IsPrime.ne_top' ?_
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq, map_natCast, h]
      simpa using hO
    rw [← IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver' l K hK.zeta_spec P]
    exact h
  have hp := hK.zeta_spec.zeta_sub_one_prime'
  have h0 : Ideal.span {hK.zeta_spec.toInteger - 1} ≠ ⊥ := fun e => hp.ne_zero (Ideal.span_singleton_eq_bot.1 e)
  have hP := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  obtain ⟨σ, s1, s2⟩ := placesConjugateOfRestrictEq_holds K O O' fun z hz =>
    ⟨fun h => mem_valuationSubring_of_same_prime j hP h0 (one O hO) (one O' hO') (z := ⟨z, hz⟩) h,
      fun h => mem_valuationSubring_of_same_prime j hP h0 (one O' hO') (one O hO) (z := ⟨z, hz⟩) h⟩
  exact ⟨σ, hH ▸ (on_r_mem K σ).2 s1, s2⟩

end AbsoluteGrothendieck.ThricePuncturedLine
