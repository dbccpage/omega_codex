import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.DecompositionGroupSurjectivity.Defs

namespace AbsoluteGrothendieck.ThricePuncturedLine
open NumberField

theorem on_ram (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (P : Ideal (𝓞 L)) [P.IsMaximal] (h : ¬ Algebra.IsUnramifiedAt (𝓞 K) P) :
    ∃ g : L ≃ₐ[K] L, g ≠ 1 ∧ (∀ x : 𝓞 L, ∃ y : 𝓞 L, (y : L) = g x ∧ y - x ∈ P) ∧
      ∀ x : 𝓞 L, ∃ y : 𝓞 L, (y : L) = g⁻¹ x ∧ y - x ∈ P := by
  have h1 : P.inertia (L ≃ₐ[K] L) ≠ ⊥ := fun h2 => h (by
    have h3 := Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[K] L) (P.under (𝓞 K)) P
    rw [h2, Subgroup.card_bot, Ideal.ramificationIdxIn_eq_ramificationIdx _ P (L ≃ₐ[K] L)] at h3
    exact Ideal.ramificationIdx_eq_one_iff.1 h3.symm)
  obtain ⟨⟨g, hg⟩, h2⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 h1
  exact ⟨g, fun h3 => h2 (Subtype.ext h3), fun x => ⟨g • x, rfl, hg x⟩,
    fun x => ⟨g⁻¹ • x, rfl, (P.inertia (L ≃ₐ[K] L)).inv_mem hg x⟩⟩

theorem on_val {R Ω : Type} [CommRing R] [Field Ω] (j : R →+* Ω) (hj : Function.Injective j) (P : Ideal R)
    [hP : P.IsMaximal] : ∃ O : ValuationSubring Ω, (∀ x : R, j x ∈ O) ∧ ∀ x : R, j x ∈ O.nonunits ↔ x ∈ P := by
  have hs := j.rangeRestrict_surjective
  have hi : Function.Injective j.rangeRestrict := fun a b h => hj (congrArg Subtype.val h)
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (P.map j.rangeRestrict) fun h =>
    hP.ne_top (by rw [← Ideal.comap_map_of_bijective j.rangeRestrict ⟨hi, hs⟩ (I := P), h, Ideal.comap_top])
  have h3 : ∀ x : R, j x ∈ O := fun x => h1 ⟨x, rfl⟩
  have h4 : ∀ x ∈ P, j x ∈ O.nonunits := fun x hx => h2 ⟨j.rangeRestrict x, Ideal.mem_map_of_mem _ hx, rfl⟩
  refine ⟨O, h3, fun x => ⟨fun hx => ?_, h4 x⟩⟩
  by_contra hn
  obtain ⟨y, p, hp, h5⟩ := hP.exists_inv hn
  have h6 : O.valuation (j y * j x + j p) < 1 := by
    refine Valuation.map_add_lt _ ?_ (O.mem_nonunits_iff.1 (h4 p hp))
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right ((O.valuation_le_one_iff _).2 (h3 y)) zero_le
      (O.mem_nonunits_iff.1 hx)
  rw [← map_mul, ← map_add, h5, map_one, map_one] at h6
  exact lt_irrefl _ h6

theorem on_keep {L Ω : Type} [Field L] [NumberField L] [Field Ω] (j : L →+* Ω) {P : Ideal (𝓞 L)} [hP : P.IsMaximal]
    {O : ValuationSubring Ω} (h1 : ∀ x : 𝓞 L, j x ∈ O) (h2 : ∀ x : 𝓞 L, j x ∈ O.nonunits ↔ x ∈ P)
    (f : L →+* L) (hf : ∀ x : 𝓞 L, ∃ y : 𝓞 L, (y : L) = f x ∧ y - x ∈ P) {z : L} (hz : j z ∈ O) :
    j (f z) - j z ∈ O.nonunits := by
  have le : ∀ x : 𝓞 L, O.valuation (j x) ≤ 1 := fun x => (O.valuation_le_one_iff _).2 (h1 x)
  have eq : ∀ x : 𝓞 L, x ∉ P → O.valuation (j x) = 1 := fun x hx =>
    (le x).eq_or_lt.resolve_right fun h => hx ((h2 x).1 (O.mem_nonunits_iff.2 h))
  have key : ∃ a b : 𝓞 L, b ∉ P ∧ z * b = a := by
    obtain ⟨n, d, h | h⟩ := IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq
      (⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField L)⟩ :
        IsDedekindDomain.HeightOneSpectrum (𝓞 L)) z
    · exact ⟨n, d, d.2, h⟩
    · refine ⟨d, n, fun hn => ?_, h⟩
      have h3 := congrArg (fun w : L => O.valuation (j w)) h
      simp only [map_mul] at h3
      have h4 := mul_lt_one_of_nonneg_of_lt_one_right ((O.valuation_le_one_iff _).2 hz) zero_le
        (O.mem_nonunits_iff.1 ((h2 n).2 hn))
      exact h4.ne (h3.trans (eq d d.2))
  obtain ⟨a, b, hb, hab⟩ := key
  obtain ⟨a', ha, ha'⟩ := hf a
  obtain ⟨b', hb1, hb'⟩ := hf b
  have hb2 : b' ∉ P := fun h => hb (by simpa using P.sub_mem h hb')
  have e1 : f z * b' = a' := by rw [hb1, ha, ← map_mul, hab]
  have e2 : (f z - z) * b * b' = (((a' - a) * b - a * (b' - b) : 𝓞 L) : L) := by
    push_cast
    linear_combination (b : L) * e1 - (b' : L) * hab
  have h5 := O.mem_nonunits_iff.1 ((h2 _).2 (P.sub_mem (P.mul_mem_right b ha') (P.mul_mem_left a hb')))
  rw [← e2, map_mul, map_mul, map_mul, map_mul, eq b hb, eq b' hb2, mul_one, mul_one, map_sub] at h5
  exact O.mem_nonunits_iff.2 h5

theorem on_prime {L : Type} [Field L] [NumberField L] (P : Ideal (𝓞 L)) [hP : P.IsMaximal] :
    ∃ q : ℕ, q.Prime ∧ (q : 𝓞 L) ∈ P := by
  have h0 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField L)
  have : Finite (𝓞 L ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P h0
  letI := Ideal.Quotient.field P
  refine ⟨ringChar (𝓞 L ⧸ P), CharP.char_is_prime (𝓞 L ⧸ P) _, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.Nat.cast_ringChar

end AbsoluteGrothendieck.ThricePuncturedLine
