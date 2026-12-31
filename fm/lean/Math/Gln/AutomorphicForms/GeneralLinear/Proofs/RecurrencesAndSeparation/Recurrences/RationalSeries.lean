import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerRecurrences

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RecurrenceRationalSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation

theorem rec0 (L : ℂ[X]) (a : ℕ → ℂ) (h : ∀ j, auxiliaryTransform L a j = 0) (j : ℕ) : ∑ i ∈ Finset.range (L.natDegree + 1), L.coeff i * a (j + i) = 0 := by
  have := h j
  unfold auxiliaryTransform at this
  rwa [Polynomial.sum_over_range _ (by intro; simp)] at this

theorem grow (L : ℂ[X]) (a : ℕ → ℂ) (hL : L ≠ 0) (h : ∀ j, auxiliaryTransform L a j = 0) : ∃ C B : ℝ, 0 ≤ C ∧ 1 ≤ B ∧ ∀ j, ‖a j‖ ≤ C * B ^ j := by
  have hrc := rec0 L a h
  set N := L.natDegree with hN
  have lc0 : L.coeff N ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hL
  have lcp : 0 < ‖L.coeff N‖ := norm_pos_iff.2 lc0
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ i ∈ Finset.range N, ‖L.coeff i‖ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + T / ‖L.coeff N‖ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ m ∈ Finset.range N, ‖a m‖ := ⟨_, rfl⟩
  have T0 : 0 ≤ T := hT ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
  have C0 : 0 ≤ C := hC ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
  have B1 : 1 ≤ B := hB ▸ le_add_of_nonneg_right (div_nonneg T0 lcp.le)
  have Bp : 0 < B := by linarith
  have TB : T ≤ ‖L.coeff N‖ * B := by
    have : ‖L.coeff N‖ * B = ‖L.coeff N‖ + T := by rw [hB]; field_simp
    rw [this]; linarith
  refine ⟨C, B, C0, B1, fun j => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : j < N
    · calc ‖a j‖ ≤ C := hC ▸ Finset.single_le_sum (f := fun m => ‖a m‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 hj)
        _ ≤ C * B ^ j := le_mul_of_one_le_right C0 (one_le_pow₀ B1)
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + N := ⟨j - N, by omega⟩
      have e := hrc j'
      rw [Finset.sum_range_succ] at e
      have e2 : L.coeff N * a (j' + N) = -∑ i ∈ Finset.range N, L.coeff i * a (j' + i) := by linear_combination e
      have n1 : ‖L.coeff N‖ * ‖a (j' + N)‖ ≤ ∑ i ∈ Finset.range N, ‖L.coeff i‖ * ‖a (j' + i)‖ := by
        rw [← norm_mul, e2, norm_neg]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_mul _ _).le)
      have n2 : ∑ i ∈ Finset.range N, ‖L.coeff i‖ * ‖a (j' + i)‖ ≤ ∑ i ∈ Finset.range N, ‖L.coeff i‖ * (C * B ^ (j' + N) / B) := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hi' := Finset.mem_range.1 hi
        refine (ih (j' + i) (by omega)).trans ?_
        rw [le_div_iff₀ Bp, mul_assoc, ← pow_succ]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ B1 (by omega)) C0
      rw [← Finset.sum_mul, ← hT] at n2
      have n3 : T * (C * B ^ (j' + N) / B) ≤ ‖L.coeff N‖ * (C * B ^ (j' + N)) := by
        have nn : 0 ≤ C * B ^ (j' + N) / B := div_nonneg (mul_nonneg C0 (pow_nonneg Bp.le _)) Bp.le
        calc T * (C * B ^ (j' + N) / B) ≤ ‖L.coeff N‖ * B * (C * B ^ (j' + N) / B) := mul_le_mul_of_nonneg_right TB nn
          _ = ‖L.coeff N‖ * (C * B ^ (j' + N)) := by field_simp
      exact le_of_mul_le_mul_left (n1.trans (n2.trans n3)) lcp

theorem rev_eval (L : ℂ[X]) (x : ℂ) : L.reverse.eval x = ∑ i ∈ Finset.range (L.natDegree + 1), L.coeff i * x ^ (L.natDegree - i) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.reverse_natDegree_le L)), ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by omega)]
  congr 2; omega

theorem main : RecurrencesAndSeparation.RecurrentSequenceRationalSeries := by
  intro L a hL h
  obtain ⟨C, B, C0, B1, hg⟩ := grow L a hL h
  have hrc := rec0 L a h
  have Bp : 0 < B := by linarith
  set N := L.natDegree with hN
  refine ⟨∑ i ∈ Finset.range (N + 1), Polynomial.C (L.coeff i) * X ^ (N - i) * ∑ m ∈ Finset.range i, Polynomial.C (a m) * X ^ m, B⁻¹, inv_pos.2 Bp, fun x hx => ?_⟩
  have hr : B * ‖x‖ < 1 := by
    have := mul_lt_mul_of_pos_left hx Bp
    rwa [mul_inv_cancel₀ Bp.ne'] at this
  have hf : Summable fun j => x ^ j * a j := by
    refine Summable.of_norm_bounded (g := fun j => C * (B * ‖x‖) ^ j)
      ((summable_geometric_of_lt_one (mul_nonneg Bp.le (norm_nonneg _)) hr).mul_left C) fun j => ?_
    rw [norm_mul, norm_pow, mul_pow]
    calc ‖x‖ ^ j * ‖a j‖ ≤ ‖x‖ ^ j * (C * B ^ j) := mul_le_mul_of_nonneg_left (hg j) (pow_nonneg (norm_nonneg _) _)
      _ = C * (B ^ j * ‖x‖ ^ j) := by ring
  refine ⟨hf, ?_⟩
  have t0 : ∀ j, ∑ i ∈ Finset.range (N + 1), L.coeff i * x ^ (N - i) * (x ^ (j + i) * a (j + i)) = 0 := fun j => by
    have : ∀ i ∈ Finset.range (N + 1), L.coeff i * x ^ (N - i) * (x ^ (j + i) * a (j + i)) = x ^ (j + N) * (L.coeff i * a (j + i)) := fun i hi => by
      have hi' := Finset.mem_range.1 hi
      have : x ^ (j + N) = x ^ (N - i) * x ^ (j + i) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hrc j, mul_zero]
  have sh : ∀ i, Summable fun j => x ^ (j + i) * a (j + i) := fun i => (summable_nat_add_iff i).2 hf
  have key : ∑ i ∈ Finset.range (N + 1), L.coeff i * x ^ (N - i) * ∑' j, x ^ (j + i) * a (j + i) = 0 := by
    rw [← Finset.sum_congr rfl fun i _ => tsum_mul_left, ← Summable.tsum_finsetSum fun i _ => (sh i).mul_left _]
    simp only [t0, tsum_zero]
  have cut : ∀ i, ∑' j, x ^ (j + i) * a (j + i) = (∑' j, x ^ j * a j) - ∑ m ∈ Finset.range i, x ^ m * a m := fun i => by
    rw [← hf.sum_add_tsum_nat_add i]; ring
  simp only [cut, mul_sub, Finset.sum_sub_distrib] at key
  rw [rev_eval, Finset.sum_mul, sub_eq_zero.1 key]
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact Finset.sum_congr rfl fun i _ => by congr 1; exact Finset.sum_congr rfl fun m _ => mul_comm _ _

end GeneralLinearForms.Proofs₂.RecurrenceRationalSeries
