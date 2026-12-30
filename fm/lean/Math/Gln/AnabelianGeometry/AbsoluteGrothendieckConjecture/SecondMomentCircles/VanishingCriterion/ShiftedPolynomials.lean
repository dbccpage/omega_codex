import Mathlib

namespace AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

def shiftedPowerSumPoly (d : ℕ → ℕ → ℤ_[p]) (n : ℕ) : ℤ_[p][X] :=
  ∑ a ∈ Finset.range (p ^ n), C (d n a) * (X + 1) ^ a

def shiftedPowerSumPolyModP (d : ℕ → ℕ → ℤ_[p]) (n : ℕ) : (ZMod p)[X] :=
  ∑ a ∈ Finset.range (p ^ n), C (PadicInt.toZMod (d n a)) * (X + 1) ^ a

theorem map_shiftedPowerSumPoly_toZMod (d : ℕ → ℕ → ℤ_[p]) (n : ℕ) : (shiftedPowerSumPoly d n).map PadicInt.toZMod = shiftedPowerSumPolyModP d n := by
  simp [shiftedPowerSumPoly, shiftedPowerSumPolyModP, Polynomial.map_sum]

theorem toZMod_coeff_shiftedPowerSumPoly (d : ℕ → ℕ → ℤ_[p]) (n i : ℕ) :
    PadicInt.toZMod ((shiftedPowerSumPoly d n).coeff i) = (shiftedPowerSumPolyModP d n).coeff i := by
  rw [← map_shiftedPowerSumPoly_toZMod, coeff_map]

theorem toZMod_eq_zero_iff_norm_lt_one₂ (z : ℤ_[p]) : PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

theorem coeff_shiftedPowerSumPolyModP (d : ℕ → ℕ → ℤ_[p]) (n i : ℕ) :
    (shiftedPowerSumPolyModP d n).coeff i = ∑ a ∈ Finset.range (p ^ n), PadicInt.toZMod (d n a) * (a.choose i : ZMod p) := by
  simp [shiftedPowerSumPolyModP, finset_sum_coeff, coeff_C_mul, coeff_X_add_one_pow]

theorem coeff_Q_big (d : ℕ → ℕ → ℤ_[p]) (n i : ℕ) (hi : p ^ n ≤ i) : (shiftedPowerSumPolyModP d n).coeff i = 0 := by
  rw [coeff_shiftedPowerSumPolyModP]
  refine Finset.sum_eq_zero (fun a ha => ?_)
  rw [Nat.choose_eq_zero_of_lt (lt_of_lt_of_le (Finset.mem_range.1 ha) hi)]
  simp

theorem eq_zero_of_sum_C_mul_X_add_one_pow (N : ℕ) (c : ℕ → ZMod p)
    (h : ∑ a ∈ Finset.range N, C (c a) * (X + 1) ^ a = 0) : ∀ a < N, c a = 0 := by
  induction N with
  | zero => intro a ha; omega
  | succ N ih =>
    rw [Finset.sum_range_succ] at h
    have hc : c N = 0 := by
      have := congrArg (fun P => Polynomial.coeff P N) h
      simp only [coeff_add, finset_sum_coeff, coeff_C_mul, coeff_X_add_one_pow, coeff_zero] at this
      rw [Finset.sum_eq_zero (fun a ha => by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 ha)]; simp), Nat.choose_self] at this
      simpa using this
    rw [hc, C_0, zero_mul, add_zero] at h
    intro a ha
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h' | rfl
    · exact ih h a h'
    · exact hc

section compat
variable (d : ℕ → ℕ → ℤ_[p])
  (hadd : ∀ n a, d n a =
    ∑ c ∈ (Finset.range (p ^ (n + 1))).filter (fun c => c % p ^ n = a), d (n + 1) c)
include hadd

theorem X_pow_dvd_shiftedPowerSumPolyModP_succ_sub (n : ℕ) : (X : (ZMod p)[X]) ^ (p ^ n) ∣ shiftedPowerSumPolyModP d (n + 1) - shiftedPowerSumPolyModP d n := by
  have e1 : shiftedPowerSumPolyModP d n = ∑ c ∈ Finset.range (p ^ (n + 1)),
      C (PadicInt.toZMod (d (n + 1) c)) * (X + 1) ^ (c % p ^ n) := by
    rw [shiftedPowerSumPolyModP, ← Finset.sum_fiberwise_of_maps_to (s := Finset.range (p ^ (n + 1)))
      (t := Finset.range (p ^ n)) (g := fun c => c % p ^ n)
      (fun c _ => Finset.mem_range.2 (Nat.mod_lt _ (pow_pos hp.out.pos _)))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hadd n a, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    rw [(Finset.mem_filter.1 hc).2]
  rw [e1, shiftedPowerSumPolyModP, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum (fun c _ => ?_)
  rw [← mul_sub]
  refine Dvd.dvd.mul_left ?_ _
  have hfr : (X + 1 : (ZMod p)[X]) ^ (p ^ n) = X ^ (p ^ n) + 1 := by
    rw [add_pow_char_pow, one_pow]
  have hc : (X + 1 : (ZMod p)[X]) ^ c = (X + 1) ^ (c % p ^ n) * (X ^ (p ^ n) + 1) ^ (c / p ^ n) := by
    conv_lhs => rw [← Nat.mod_add_div c (p ^ n)]
    rw [pow_add, pow_mul, hfr]
  rw [hc, ← mul_sub_one]
  refine dvd_mul_of_dvd_right ?_ _
  have := sub_dvd_pow_sub_pow (X ^ (p ^ n) + 1 : (ZMod p)[X]) 1 (c / p ^ n)
  simpa using this

theorem X_pow_dvd_shiftedPowerSumPolyModP_add_sub (n : ℕ) : ∀ m, (X : (ZMod p)[X]) ^ (p ^ n) ∣ shiftedPowerSumPolyModP d (n + m) - shiftedPowerSumPolyModP d n := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have e : shiftedPowerSumPolyModP d (n + (m + 1)) - shiftedPowerSumPolyModP d n =
        (shiftedPowerSumPolyModP d (n + m + 1) - shiftedPowerSumPolyModP d (n + m)) + (shiftedPowerSumPolyModP d (n + m) - shiftedPowerSumPolyModP d n) := by
      rw [← add_assoc]; ring
    rw [e]
    refine dvd_add ((pow_dvd_pow _ ?_).trans (X_pow_dvd_shiftedPowerSumPolyModP_succ_sub d hadd (n + m))) ih
    exact Nat.pow_le_pow_right hp.out.pos (by omega)

theorem coeff_shiftedPowerSumPolyModP_eq_of_le (n M i : ℕ) (hM : n ≤ M) (hi : i < p ^ n) :
    (shiftedPowerSumPolyModP d M).coeff i = (shiftedPowerSumPolyModP d n).coeff i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM
  obtain ⟨G, hG⟩ := X_pow_dvd_shiftedPowerSumPolyModP_add_sub d hadd n m
  have := congrArg (fun P => P.coeff i) hG
  simp only [coeff_sub, coeff_X_pow_mul', if_neg (not_le.2 hi)] at this
  exact sub_eq_zero.1 this

end compat

end
end AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
