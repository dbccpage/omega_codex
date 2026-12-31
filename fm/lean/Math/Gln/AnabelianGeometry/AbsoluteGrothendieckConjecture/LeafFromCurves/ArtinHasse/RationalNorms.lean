import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.ArtinHasse.FormalExponential

namespace AbsoluteGrothendieck.TiltCurvesLeaf

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem inv_prime_cast_lt_one : (p : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem norm_nat_of_not_dvd (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) {n : ℕ} (hn : ¬ p ∣ n) :
    ‖(n : K)‖ = 1 := by
  have hpp : p.Prime := Fact.out
  have hcop : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hpp).mpr hn
  have hb := Nat.gcd_eq_gcd_ab p n
  rw [Nat.Coprime.gcd_eq_one hcop] at hb
  have h1 : (1 : K) = (p : K) * (Nat.gcdA p n : K) + (n : K) * (Nat.gcdB p n : K) := by
    have := congrArg (Int.cast : ℤ → K) hb
    push_cast at this
    exact this
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one K n) ?_
  by_contra hc
  push Not at hc
  have : ‖(1 : K)‖ < 1 := by
    rw [h1]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul, hp]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity)
        (IsUltrametricDist.norm_intCast_le_one K _)) inv_prime_cast_lt_one
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
        (IsUltrametricDist.norm_intCast_le_one K _)) hc
  simp at this

theorem norm_natCast_eq_inv_pow_padicValNat₃ (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) {n : ℕ} (hn : n ≠ 0) :
    ‖(n : K)‖ = (p : ℝ)⁻¹ ^ padicValNat p n := by
  have hpp : p.Prime := Fact.out
  have he := Nat.ordProj_mul_ordCompl_eq_self n p
  have hnd := Nat.not_dvd_ordCompl hpp hn
  rw [Nat.factorization_def n hpp] at he hnd
  conv_lhs => rw [← he]
  rw [Nat.cast_mul, norm_mul, norm_nat_of_not_dvd hp hnd, mul_one, Nat.cast_pow, norm_pow, hp]

theorem norm_int_of_not_dvd (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) {z : ℤ} (hz : ¬ p ∣ z.natAbs) :
    ‖(z : K)‖ = 1 := by
  rcases Int.natAbs_eq z with h | h
  · rw [h, Int.cast_natCast]; exact norm_nat_of_not_dvd hp hz
  · rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]; exact norm_nat_of_not_dvd hp hz

theorem norm_rat_le_one_iff [CharZero K] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) (q : ℚ) :
    ‖(q : K)‖ ≤ 1 ↔ ¬ p ∣ q.den := by
  have hd0 : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hdpos : 0 < ‖(q.den : K)‖ := norm_pos_iff.mpr hd0
  rw [Rat.cast_def, norm_div]
  constructor
  · intro hq hdvd
    have hnum : ¬ p ∣ q.num.natAbs := by
      intro h
      have h2 := Nat.dvd_gcd h hdvd
      rw [Nat.Coprime.gcd_eq_one q.reduced] at h2
      exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.mp h2)
    rw [norm_int_of_not_dvd hp hnum] at hq
    obtain ⟨k, hk⟩ := hdvd
    have hle : ‖(q.den : K)‖ ≤ (p : ℝ)⁻¹ := by
      rw [hk, Nat.cast_mul, norm_mul, hp]
      exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one K k)
    have : (1 : ℝ) ≤ ‖(q.den : K)‖ := by
      rwa [div_le_one hdpos] at hq
    linarith [inv_prime_cast_lt_one (p := p)]
  · intro hd
    rw [norm_nat_of_not_dvd hp hd, div_one]
    exact IsUltrametricDist.norm_intCast_le_one K _

end

end AbsoluteGrothendieck.TiltCurvesLeaf
