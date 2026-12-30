import Gln.Reciprocity.RegularWeight.Analysis.PowerSeries.AdicExponential

open IsLocalRing Nat PeriodModule.AdicLimitSeries PeriodModule.IntLocalizedAtPrime PeriodModule.ExpSeriesCoefficients PeriodModule.ExpSeriesSurjective

namespace ArtinAllFieldsProofs.CrystallineUnitCharacters.PadicExponentialSeries
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [IsLocalRing R]

noncomputable def ser (hp : (p : R) ∈ maximalIdeal R) (q u : R) : R := adicSeriesSum q (eterm hp u)

theorem adicPartialSum_exp_add (hp : (p : R) ∈ maximalIdeal R) (q u v : R) (N : ℕ) :
    adicPartialSum q (eterm hp (u + v)) N = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
      q ^ i * eterm hp u i * (q ^ j * eterm hp v j) := by
  rw [← tri_sum, adicPartialSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [eterm, add_pow, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := by rw [Finset.mem_range] at hi; omega
  have e := wc_mul_choose hp hin
  have ep : q ^ n = q ^ i * q ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hin]
  rw [eterm, eterm, ep]
  linear_combination (q ^ i * q ^ (n - i) * u ^ i * v ^ (n - i)) * e

theorem adicPartialSum_exp_mul_sub_mem_maximalIdeal_pow (hp : (p : R) ∈ maximalIdeal R) {q : R} (hq : q ∈ maximalIdeal R) (u v : R) (N : ℕ) :
    adicPartialSum q (eterm hp u) N * adicPartialSum q (eterm hp v) N - adicPartialSum q (eterm hp (u + v)) N ∈ maximalIdeal R ^ N := by
  rw [adicPartialSum_exp_add, adicPartialSum, adicPartialSum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [← Finset.sum_range_add_sum_Ico _ (show N - i ≤ N by omega), add_sub_cancel_left]
  refine Ideal.sum_mem _ fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  have hm : q ^ (i + j) ∈ maximalIdeal R ^ N :=
    Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow hq _)
  rw [show q ^ i * eterm hp u i * (q ^ j * eterm hp v j) =
    q ^ (i + j) * (eterm hp u i * eterm hp v j) by rw [pow_add]; ring]
  exact Ideal.mul_mem_right _ _ hm

variable (hc : IsAdicComplete (maximalIdeal R) R) (hp : (p : R) ∈ maximalIdeal R) {q : R} (hq : q ∈ maximalIdeal R)
include hc hq

theorem ser_add (u v : R) : ser hp q (u + v) = ser hp q u * ser hp q v := by
  refine adicSeriesSum_eq_of_limit hc hq (lim_congr (lim_mul (isLimM_partialSum_ssum hc hq _) (isLimM_partialSum_ssum hc hq _)) fun n => ?_)
  rw [← neg_sub, neg_mem_iff]
  exact adicPartialSum_exp_mul_sub_mem_maximalIdeal_pow hp hq u v n

theorem ser_zero : ser hp q 0 = 1 := by
  refine adicSeriesSum_eq_of_limit hc hq (lim_of_ev 1 fun n hn => ?_)
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [adicPartialSum, Finset.sum_range_succ']
  simp [eterm, primePowDivFactorial_zero]

theorem ser_neg (u : R) : ser hp q u * ser hp q (-u) = 1 := by
  rw [← ser_add hc hp hq, add_neg_cancel, ser_zero hc hp hq]

theorem ser_nat (u : R) (n : ℕ) : ser hp q ((n : R) * u) = ser hp q u ^ n := by
  induction n with
  | zero => simp [ser_zero hc hp hq]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ser_add hc hp hq, ih, pow_succ]

theorem adicSum_const_mul (d : R) (y : ℕ → R) : adicSeriesSum q (fun m => d * y m) = d * adicSeriesSum q y := by
  refine adicSeriesSum_eq_of_limit hc hq ?_
  have := lim_mul (lim_const d) (isLimM_partialSum_ssum hc hq y)
  refine fun K => (this K).imp fun M hM n hn => ?_
  have e : adicPartialSum q (fun m => d * y m) n = d * adicPartialSum q y n := by
    rw [adicPartialSum, adicPartialSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  exact hM n hn

theorem ser_dvd (u : R) : q * ((p : R) * u) ∣ ser hp q u - 1 := by
  have hs := ssum_eq_partialSum_add_tail hc hq (eterm hp u) 1
  have e : (fun m => eterm hp u (1 + m)) = fun m => ((p : R) * u) * (localizedIntMap hp (expCoeffDivP (1 + m)) * u ^ m) := by
    funext m
    rw [eterm, wc, expCoeff_eq_prime_mul (1 + m) (by omega), map_mul, map_natCast, pow_add, pow_one]
    ring
  rw [ser, hs, e, adicSum_const_mul hc hq]
  refine ⟨adicSeriesSum q (fun m => localizedIntMap hp (expCoeffDivP (1 + m)) * u ^ m), ?_⟩
  simp only [adicPartialSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, eterm, primePowDivFactorial_zero]
  ring

omit hc hq in
theorem ser_p (u : R) : ser hp q ((p : R) * u) = auxTermOne hp (q * u) := by
  have e : adicPartialSum q (eterm hp ((p : R) * u)) = adicPartialSum (p : R) (eterm hp (q * u)) := by
    funext N
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [eterm, eterm, mul_pow, mul_pow]; ring
  rw [ser, auxTermOne, adicSeriesSum, adicSeriesSum, e]

end ArtinAllFieldsProofs.CrystallineUnitCharacters.PadicExponentialSeries
