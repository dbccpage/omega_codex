import Gln.AutomorphicForms.GeneralLinear.Proofs.SphericalZetaIntegral.CompleteHomogeneousBound

open Filter Complex
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CompleteHomogeneousBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.SphericalZetaIntegral

theorem norm_completeHomogeneous_le_pow (β : Multiset ℂ) (n j : ℕ) : ‖hsn (fun i => β.esymm i) β.card n j‖ ≤ (2 ^ n * C1 β) ^ j := by
  have h1 := C1_one β
  induction n generalizing j with
  | zero =>
    rw [hsn]
    by_cases h : j = 0
    · subst h; simp
    · rw [if_neg h, norm_zero]; positivity
  | succ n ih =>
    have hC : C1 β ≤ 2 ^ n * C1 β := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
    have hp : (0 : ℝ) ≤ 2 ^ n * C1 β := by positivity
    rw [hsn]
    calc _ ≤ ∑ i ∈ Finset.range (j + 1), (2 ^ n * C1 β) ^ j := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          have : (2 ^ n * C1 β) ^ j = (2 ^ n * C1 β) ^ i * (2 ^ n * C1 β) ^ (j - i) := by
            rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; omega
          rw [norm_mul, this]
          exact mul_le_mul ((hs_bd β i).trans (pow_le_pow_left₀ (by linarith) hC i)) (ih _) (norm_nonneg _) (by positivity)
      _ = ((j + 1 : ℕ) : ℝ) * (2 ^ n * C1 β) ^ j := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 2 ^ j * (2 ^ n * C1 β) ^ j := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.lt_two_pow_self
      _ = (2 ^ (n + 1) * C1 β) ^ j := by rw [← mul_pow]; ring

theorem all (β : Multiset ℂ) (n : ℕ) (X : ℂ) (hX : ‖X‖ * (2 ^ n * C1 β) < 1) :
    (∑' j, hsn (fun i => β.esymm i) β.card n j * X ^ j) * eulerFactorPolynomial β X ^ n = 1 := by
  have h1 := C1_one β
  induction n with
  | zero =>
    rw [tsum_eq_single 0]
    · simp [hsn]
    · intro j hj; simp [hsn, hj]
  | succ n ih =>
    have hn : ‖X‖ * (2 ^ n * C1 β) < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by
      rw [pow_succ]; nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]) (norm_nonneg _)) hX
    have h0 : ‖X‖ * C1 β < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)) (norm_nonneg _)) hn
    have s1 := sm (by linarith) (hs_bd β) h0
    have s2 := sm (by positivity) (norm_completeHomogeneous_le_pow β n) hn
    have e : (∑' j, hsn (fun i => β.esymm i) β.card (n + 1) j * X ^ j) =
        (∑' j, hs (fun i => β.esymm i) β.card j * X ^ j) * ∑' j, hsn (fun i => β.esymm i) β.card n j * X ^ j := by
      rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm s1 s2]
      refine tsum_congr fun j => ?_
      rw [hsn, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : X ^ j = X ^ i * X ^ (j - i) := by
        rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; omega
      rw [this]; ring
    rw [e, pow_succ]
    calc _ = ((∑' j, hs (fun i => β.esymm i) β.card j * X ^ j) * eulerFactorPolynomial β X) *
          ((∑' j, hsn (fun i => β.esymm i) β.card n j * X ^ j) * eulerFactorPolynomial β X ^ n) := by ring
      _ = 1 := by rw [one β X s1, ih hn, one_mul]

theorem main : CompleteSymmetricPowerSeries := by
  intro m n β hm
  subst hm
  exact ⟨2 ^ n * C1 β, norm_completeHomogeneous_le_pow β n, fun X hX => all β n X hX⟩

end GeneralLinearForms.Proofs₂.CompleteHomogeneousBounds
