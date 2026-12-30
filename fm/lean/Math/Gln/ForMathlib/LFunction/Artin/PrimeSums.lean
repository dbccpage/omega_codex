import Gln.ForMathlib.LFunction.Artin.Frobenius
import Gln.ForMathlib.NumberField.Discriminant.Bounds
import Gln.ForMathlib.NumberField.Prime.Counting
import Gln.ForMathlib.NumberField.Prime.Weight
later_mathlib

open Function LSeries IsDedekindDomain

namespace NumberField

variable {L : Type} [Field L] [NumberField L] {p : ℕ}

theorem not_dvd_discr_of_lt (lt : |discr L| < p) : ¬(p : ℤ) ∣ discr L := fun dvd =>
  discr_ne_zero L (Int.eq_zero_of_abs_lt_dvd dvd lt)

theorem sum_normalizedLogNorm_eq_log (hp : p.Prime) (not_dvd : ¬(p : ℤ) ∣ discr L) :
    ∑ 𝔭 ∈ primesAbove L {p}, 𝔭.normalizedLogNorm = Real.log p := by
  have ord_eq (𝔭 : HeightOneSpectrum (𝓞 L)) :
      𝔭.ord (p : L) = if 𝔭.residueChar = p then 1 else 0 := by
    split_ifs with above
    · rw [← above, 𝔭.ord_residueChar, Nat.cast_eq_one]
      exact by_contra fun ne =>
        not_dvd ((dvd_discr_iff_exists_ramificationIdx_ne_one L hp).2 ⟨𝔭, above, ne⟩)
    · exact 𝔭.ord_natCast_of_not_dvd (by rwa [Nat.prime_dvd_prime_iff_eq 𝔭.residueChar_prime hp])
  rw [← primeAverage_ord_natCast (K := L) p,
    primeAverage_eq_sum (S := primesAbove L {p}) (by simp +contextual [ord_eq]), Finset.sum_div]
  exact Finset.sum_congr rfl (by simp +contextual [ord_eq, HeightOneSpectrum.normalizedLogNorm])

theorem sum_weight_primesAbove_le_sq (Q B : ℕ) :
    ∑ 𝔭 ∈ primesAbove L (Finset.Icc Q B), 𝔭.normalizedLogNorm ≤ B ^ 2 := by
  calc _ = truncatedCount (K := L) (primesAbove L (Finset.Icc Q B)) := by
        simp only [truncatedCount_coe, HeightOneSpectrum.normalizedLogNorm, Finset.sum_div]
    _ ≤ Real.log B.factorial :=
        truncatedCount_le_log_of_residueChar_dvd B.factorial_ne_zero fun 𝔭 h𝔭 =>
          Nat.dvd_factorial 𝔭.residueChar_prime.pos (by simp_all)
    _ ≤ B ^ 2 := by
        grw [B.factorial_le_pow, Nat.cast_pow, Real.log_pow, Real.log_le_self B.cast_nonneg, sq]

theorem exists_actsAsPow_residueChar [IsGalois ℚ L] (𝔭 : HeightOneSpectrum (𝓞 L)) :
    ∃ c : Gal(L/ℚ), ActsAsPow c 𝔭.residueChar 𝔭 := by
  obtain ⟨c, frobenius⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L/ℚ) 𝔭.asIdeal
  have card_eq : Nat.card (ℤ ⧸ 𝔭.asIdeal.under ℤ) = 𝔭.residueChar := by
    rw [← 𝔭.liesOver_span_residueChar.over, Int.card_ideal_quot]
  exact ⟨c, card_eq ▸ frobenius⟩

theorem sum_frobeniusVonMangoldt_mul_le {c : HeightOneSpectrum (𝓞 L) → Gal(L/ℚ)}
    (hc : ∀ 𝔭, ActsAsPow (c 𝔭) 𝔭.residueChar 𝔭) {Q B w : ℕ} (discr_le : |discr L| ≤ Q)
    {T : Gal(L/ℚ) → ℕ → ℝ} (hT : ∀ σ m, 0 ≤ T σ m) (hw : B ≤ 2 ^ w) :
    ∑ σ, ∑ m ∈ Finset.Iic B, roughPart Q (frobeniusVonMangoldt L σ) m * T σ m ≤
      ∑ 𝔭 ∈ primesAbove L (Finset.Ioc Q B),
        𝔭.logNorm * ∑ i ∈ Finset.range w, T (c 𝔭 ^ (i + 1)) (𝔭.residueChar ^ (i + 1)) := by
  classical
  set S := primesAbove L (Finset.Ioc Q B)
  let powers (𝔭) :=
    (Finset.range w).image fun i : ℕ => (c 𝔭 ^ (i + 1), 𝔭.residueChar ^ (i + 1))
  have occurs {σ m 𝔭} (le : m ≤ B) (rough : m ∉ (Q + 1).smoothNumbers)
      (power : ∃ i > 0, 𝔭.residueChar ^ i = m) (acts : ActsAsPow σ m 𝔭) :
      𝔭 ∈ S ∧ (σ, m) ∈ powers 𝔭 := by
    obtain ⟨_ | i, pos, rfl⟩ := power
    · contradiction
    have large : Q < 𝔭.residueChar := by
      obtain ⟨p, prime, dvd, large⟩ : ∃ p, p.Prime ∧ p ∣ 𝔭.residueChar ^ (i + 1) ∧ Q < p := by
        simpa [Nat.mem_smoothNumbers', Nat.lt_succ_iff] using rough
      rwa [Nat.prime_eq_prime_of_dvd_pow prime 𝔭.residueChar_prime dvd] at large
    obtain rfl : σ = c 𝔭 ^ (i + 1) := AlgEquiv.ext <|
      acts.smul_eq_of_not_dvd_discr (K := L) ((hc 𝔭).pow _) (not_dvd_discr_of_lt (by omega))
    have small : 𝔭.residueChar ≤ B := (Nat.le_self_pow i.succ_ne_zero _).trans le
    have short : i + 1 ≤ w :=
      (Nat.pow_le_pow_iff_right one_lt_two).1 (by grw [← hw, ← le, ← 𝔭.residueChar_prime.two_le])
    exact ⟨by simp [S, large, small], Finset.mem_image_of_mem _ (Finset.mem_range.2 short)⟩
  have weight_le (σ : Gal(L/ℚ)) (m) (hm : m ∈ Finset.Iic B) :
      roughPart Q (frobeniusVonMangoldt L σ) m ≤ ∑ 𝔭 ∈ S with (σ, m) ∈ powers 𝔭, 𝔭.logNorm := by
    refine Set.indicator_apply_le' (fun rough => ?_)
      fun _ => Finset.sum_nonneg fun 𝔭 _ => 𝔭.logNorm_pos.le
    rw [frobeniusVonMangoldt,
      finsum_cond_eq_sum_of_cond_iff
        (t := {𝔭 ∈ S | (∃ i > 0, 𝔭.residueChar ^ i = m) ∧ ActsAsPow σ m 𝔭}) _ (by grind)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by grind) fun 𝔭 _ _ => 𝔭.logNorm_pos.le
  calc _ ≤ ∑ σ, ∑ m ∈ Finset.Iic B, (∑ 𝔭 ∈ S with (σ, m) ∈ powers 𝔭, 𝔭.logNorm) * T σ m :=
        Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun m hm =>
          mul_le_mul_of_nonneg_right (weight_le σ m hm) (hT σ m)
    _ = ∑ 𝔭 ∈ S, 𝔭.logNorm * ∑ x ∈ .univ ×ˢ Finset.Iic B ∩ powers 𝔭, T x.1 x.2 := by
        simp only [← Finset.sum_product', Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm' (by grind)
    _ ≤ _ := Finset.sum_le_sum fun 𝔭 h𝔭 => by
        have := 𝔭.logNorm_pos
        grw [Finset.inter_subset_right, Finset.sum_image_le_of_nonneg fun _ _ => hT ..]
        exact fun _ _ _ => hT ..

end NumberField
