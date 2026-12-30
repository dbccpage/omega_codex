import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
namespace ArtinSoluble.Estermann
open Complex Metric
variable {G : ℂ → ℂ} {ρ : ℂ} {U M ε : ℝ}

theorem diff (h : Differentiable ℂ G) (ρ) : Differentiable ℂ (dslope G ρ) :=
  differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 h.differentiableOn)

theorem derivs (h : Differentiable ℂ G) (ρ) (i : ℕ) :
    iteratedDeriv (i + 1) G = fun z => (z - ρ) * iteratedDeriv (i + 1) (dslope G ρ) z + (i + 1 : ℕ) * iteratedDeriv i (dslope G ρ) z := by
  have e : G = fun z => (z - ρ) * iteratedDeriv 0 (dslope G ρ) z + G ρ := funext fun z => by
    rw [iteratedDeriv_zero, ← smul_eq_mul, sub_smul_dslope]; ring
  have d (n : ℕ) (z) : HasDerivAt (iteratedDeriv n (dslope G ρ)) (iteratedDeriv (n + 1) (dslope G ρ) z) z := by
    rw [iteratedDeriv_succ]; exact ((diff h ρ).contDiff.differentiable_iteratedDeriv' n z).hasDerivAt
  generalize dslope G ρ = g at *
  have m (n z) := ((hasDerivAt_id' z).sub_const ρ).fun_mul (d n z)
  induction i with
  | zero => funext z; rw [iteratedDeriv_succ (f := G), iteratedDeriv_zero (f := G), e, ((m 0 z).add_const _).deriv]; push_cast; ring
  | succ i ih => funext z; rw [iteratedDeriv_succ (f := G), ih, ((m _ z).fun_add ((d i z).const_mul _)).deriv]; push_cast; ring

theorem slope_le (G : ℂ → ℂ) (ρ s) : ‖s - ρ‖ * ‖dslope G ρ s‖ ≤ ‖G s‖ + ‖G ρ‖ := by rw [← norm_smul, sub_smul_dslope]; exact norm_sub_le _ _

theorem bound (h : Differentiable ℂ G) {R : ℝ} (b : ∀ s, dist s 2 ≤ R + 1 / 4 → ‖G s‖ ≤ U) (r : ‖G ρ‖ ≤ U) (s) (m : dist s 2 ≤ R) : ‖dslope G ρ s‖ ≤ 16 * U := by
  have far (z) (a : 1 / 8 ≤ dist z ρ) (m : dist z 2 ≤ R + 1 / 4) : ‖dslope G ρ z‖ ≤ 16 * U := by
    rw [dist_eq_norm] at a; nlinarith [slope_le G ρ z, b z m, norm_nonneg (dslope G ρ z)]
  obtain a | a := le_or_gt (1 / 8) (dist s ρ)
  · exact far s a (by linarith)
  refine norm_le_of_forall_mem_frontier_norm_le (U := ball ρ (1 / 8)) isBounded_ball (diff h ρ).diffContOnCl (fun z f => ?_) (subset_closure a)
  have f : dist z ρ = 1 / 8 := frontier_ball_subset_sphere f
  exact far z f.ge (by linarith [dist_triangle4 z ρ s 2, dist_comm s ρ])

theorem divide {ι : Type} [DecidableEq ι] (ρ : ι → ℂ) (hM : 1 ≤ M) (re : ∀ j, (ρ j).re = 1) (sep : ∀ j l, ρ j = ρ l ∨ M⁻¹ ≤ ‖ρ j - ρ l‖)
    (S : Finset ι) (k : S.card ≤ 4) (h : Differentiable ℂ G) (e0 : 0 ≤ ε) (eU : ε ≤ U) (b : ∀ s, dist s 2 ≤ 3 + S.card / 4 → ‖G s‖ ≤ U)
    (sm : ∀ j, ∀ i < (S.filter (ρ · = ρ j)).card, ‖iteratedDeriv i G (ρ j)‖ ≤ ε) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
    (∀ s, dist s 2 ≤ 3 → ‖g s‖ ≤ ((5 * M) ^ 4) ^ S.card * U) ∧ ∀ s : ℂ, 3 / 2 ≤ s.re → ‖G s / (∏ j ∈ S, (s - ρ j)) - g s‖ ≤ (2 * (5 * M) ^ 4) ^ S.card * ε := by
  induction S using Finset.induction generalizing G ε U with
  | empty => exact ⟨G, h, by simpa using b, by simp [e0]⟩
  | insert a S n ih =>
  rw [Finset.card_insert_of_notMem n] at k b ⊢
  have K : 16 ≤ (5 * M) ^ 4 := by linarith [one_le_pow₀ (n := 4) hM]
  have sa := sm a
  rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem (by simp [n])] at sa
  have ga : ‖G (ρ a)‖ ≤ ε := by simpa using sa 0 (by simp)
  obtain ⟨g, g1, g2, g3⟩ := ih (ε := (5 * M) ^ 4 * ε) (U := (5 * M) ^ 4 * U) (by omega) (diff h (ρ a)) (by positivity) (by gcongr)
    (fun s m => (bound h (fun s m => b s (by push_cast; linarith)) (ga.trans eU) s m).trans (mul_le_mul_of_nonneg_right K (e0.trans eU))) fun j i lt => by
    obtain e | far := sep j a
    · rw [e] at lt ⊢
      have := sa (i + 1) (by omega)
      simp only [derivs h (ρ a), sub_self, zero_mul, zero_add, norm_mul, Complex.norm_natCast] at this
      exact (le_mul_of_one_le_left (norm_nonneg _) (by simp)).trans (this.trans (le_mul_of_one_le_left e0 (by linarith)))
    have i4 := lt.trans_le (Finset.card_filter_le _ _)
    have s (l) (le : l ≤ i) := sm j l ((le.trans_lt lt).trans_le (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert a S))))
    have dv {z : ℂ} {l : ℕ} (h : ‖ρ j - ρ a‖ * ‖z‖ ≤ 5 * ((5 * M) ^ l * ε)) : ‖z‖ ≤ (5 * M) ^ (l + 1) * ε :=
      ((inv_mul_le_iff₀ (by positivity)).1 ((mul_le_mul_of_nonneg_right far (norm_nonneg z)).trans h)).trans_eq (by ring)
    suffices ∀ l ≤ i, ‖iteratedDeriv l (dslope G (ρ a)) (ρ j)‖ ≤ (5 * M) ^ (l + 1) * ε from
      (this i le_rfl).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) e0)
    intro l le
    induction l with
    | zero => have := s 0 le; rw [iteratedDeriv_zero] at this ⊢; exact dv (by linarith [slope_le G (ρ a) (ρ j)])
    | succ l ih =>
      refine dv ?_
      rw [← norm_mul, eq_sub_of_add_eq (congrFun (derivs h (ρ a) l) (ρ j)).symm]
      refine (norm_sub_le_of_le (s _ le) (norm_mul_le_of_le (r₁ := 4) (by rw [Complex.norm_natCast]; norm_cast; omega) (ih (by omega)))).trans ?_
      linarith [le_mul_of_one_le_left e0 (one_le_pow₀ (n := l + 1) (by linarith : 1 ≤ 5 * M))]
  generalize (5 * M) ^ 4 = C at *
  refine ⟨g, g1, fun s m => (g2 s m).trans_eq (by ring), fun s r => ?_⟩
  have d (j) : 2⁻¹ ≤ ‖s - ρ j‖ := le_trans (by rw [sub_re, re]; linarith) (re_le_norm _)
  have d' (j) : ‖(s - ρ j)⁻¹‖ ≤ 2 := by rw [norm_inv]; exact inv_le_of_inv_le₀ two_pos (d j)
  have ne : s - ρ a ≠ 0 := norm_pos_iff.1 (by linarith [d a])
  have pr : ‖(∏ j ∈ S, (s - ρ j))⁻¹‖ ≤ (2 * C) ^ S.card := by
    rw [← Finset.prod_inv_distrib, norm_prod, ← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => by linarith [d' j]
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_add_le_of_le (g3 s r)
    (norm_mul_le_of_le pr (norm_mul_le_of_le ((d' a).trans (by linarith : 2 ≤ C)) ga))).trans_eq (by ring))
  rw [Finset.prod_insert n, dslope_of_ne _ (sub_ne_zero.1 ne), slope_def_field, ← div_div]; ring

theorem stirling : ∃ C ≥ (1 : ℝ), ∀ n : ℕ, 0 < n → n.factorial ≤ C * (5 / 4) ^ n * (n / Real.exp 1) ^ n := by
  obtain ⟨c, c1, h⟩ := Stirling.tendsto_stirlingSeq_sqrt_pi.bddAbove_range.exists_ge 1
  refine ⟨c * 4, by linarith, fun n pos => ((div_le_iff₀ (by positivity)).1 (h _ ⟨n, rfl⟩)).trans ?_⟩
  rw [← mul_assoc, mul_assoc c 4]; gcongr
  have : √(2 * n : ℝ) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  linarith [one_add_mul_sub_le_pow (a := (5 / 4 : ℝ)) (by norm_num) n]

open ComplexOrder in
theorem term_le {b : ℕ → ℝ} (b0 : ∀ n, 0 ≤ b n) (ab : LSeries.abscissaOfAbsConv (fun n => b n) < (2 : ℂ).re) (n k : ℕ) :
    Real.log k ^ n * b k / k ^ 2 ≤ ‖iteratedDeriv n (LSeries fun n => b n) 2‖ := by
  have t (k) : LSeries.term (LSeries.logMul^[n] fun n => b n) 2 k = (Real.log k ^ n * b k / k ^ 2 : ℝ) := by
    rw [LSeries.term_of_ne_zero' two_ne_zero, cpow_two]; push_cast; congr 1
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', LSeries.logMul, ih]; ring
  have s := hasSum_re (LSeriesSummable_of_abscissaOfAbsConv_lt_re (f := LSeries.logMul^[n] fun n => b n) (s := 2) (by simpa using ab)).hasSum
  simp only [t, ofReal_re] at s
  rw [LSeries_iteratedDeriv _ ab, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, LSeries, tsum_congr t]
  exact (le_hasSum s k fun j _ => by have := b0 j; positivity).trans (re_le_norm _)

theorem taylor {b : ℕ → ℝ} {N : ℕ} (b0 : ∀ n, 0 ≤ b n) (sum : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => b n) s) (hN : 2 ≤ N) (NM : N ≤ M)
    (big : ∀ m, 1 ≤ b (N ^ m)) (h : Differentiable ℂ G) (bd : ∀ s, dist s 2 ≤ 3 → ‖G s‖ ≤ U) (cl : ∀ s : ℂ, 3 / 2 ≤ s.re → ‖LSeries (fun n => b n) s - G s‖ ≤ ε) (n : ℕ) :
    (n / 2) ^ n / (Real.exp n * M ^ 2) ≤ n.factorial * (U / 3 ^ n + ε / (1 / 2) ^ n) := by
  have ab (s : ℂ) (r : 1 < s.re) : LSeries.abscissaOfAbsConv (fun n => b n) < s.re :=
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1) fun y => sum y).trans_lt (EReal.coe_lt_coe_iff.2 r)
  have re (s : ℂ) (m : s ∈ closedBall 2 (1 / 2)) : 3 / 2 ≤ s.re := by
    have := (re_le_norm _).trans (mem_closedBall_iff_norm'.1 m); rw [sub_re, re_ofNat] at this; linarith
  have an := LSeries_analyticOnNhd fun n => b n
  have c1 := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n three_pos h.diffContOnCl fun s m => bd s (le_of_eq m)
  have c2 := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 2) n one_half_pos
    ((an.differentiableOn.sub h.differentiableOn).diffContOnCl_ball fun s m => ab s (by linarith [re s m])) fun s m => cl s (re s (sphere_subset_closedBall m))
  rw [iteratedDeriv_sub (an 2 (ab 2 (by simp))).contDiffAt h.contDiff.contDiffAt] at c2
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (y := (N : ℝ)) (Real.one_le_exp (x := n / 2) (by positivity)) (by exact_mod_cast hN)
  refine le_trans ?_ ((term_le b0 (ab 2 (by simp)) n (N ^ (m + 1))).trans (((norm_le_insert' _ _).trans (add_le_add c1 c2)).trans_eq (by ring)))
  have l := (Real.le_log_iff_exp_le (by positivity)).2 hi.le
  have l := mul_le_mul_of_nonneg (pow_le_pow_left₀ (by positivity) l n) (big (m + 1)) (by positivity) (b0 _)
  rw [mul_one] at l
  rw [Nat.cast_pow]
  refine div_le_div₀ (le_trans (by positivity) l) l (by positivity) ?_
  rw [show Real.exp n = Real.exp (n / 2) ^ 2 by rw [sq, ← Real.exp_add, add_halves], pow_succ (N : ℝ) m, mul_pow]; gcongr

theorem far : ∃ C ≥ (1 : ℝ), ∀ {M U ε : ℝ}, 1 ≤ M → 1 ≤ U → 0 ≤ ε →
    (∀ n : ℕ, (n / 2) ^ n / (Real.exp n * M ^ 2) ≤ n.factorial * (U / 3 ^ n + ε / (1 / 2) ^ n)) → 1 ≤ 2 * C * M ^ 2 * (4 * C * M ^ 2 * U) ^ 10 * ε := by
  obtain ⟨C, C1, st⟩ := stirling
  refine ⟨C, C1, fun {M U ε} M1 U1 e0 h => ?_⟩
  have k (n : ℕ) (pos : 0 < n) : 1 ≤ C * M ^ 2 * (U * (5 / 6) ^ n + ε * 5 ^ n) := by
    refine ((one_le_div (by positivity)).2 ((h n).trans (mul_le_mul_of_nonneg_right (st n pos) (by positivity)))).trans_eq ?_
    rw [show (6 : ℝ) = 2 * 3 by norm_num, show (4 : ℝ) = 2 * 2 by norm_num]
    simp only [div_pow, mul_pow, Real.exp_one_pow, one_pow]; field_simp
  obtain ⟨j, lo, hi⟩ := exists_nat_pow_near (x := 2 * C * M ^ 2 * U) (by grw [← C1.le, ← M1, ← U1]; norm_num) one_lt_two
  have a : (5 / 6 : ℝ) ^ (4 * (j + 1)) ≤ (2 * C * M ^ 2 * U)⁻¹ :=
    le_trans (by rw [pow_mul, ← inv_pow]; gcongr; norm_num) (inv_anti₀ (by positivity) hi.le)
  have b : (5 : ℝ) ^ (4 * (j + 1)) ≤ (4 * C * M ^ 2 * U) ^ 10 := calc
    _ ≤ (2 ^ 10 : ℝ) ^ (j + 1) := by rw [pow_mul]; gcongr ?_ ^ _; norm_num
    _ ≤ _ := by rw [pow_right_comm, pow_succ _ j]; gcongr ?_ ^ _; linarith
  have := k (4 * (j + 1)) (by omega)
  grw [a, b] at this
  rw [mul_add, show C * M ^ 2 * (U * (2 * C * M ^ 2 * U)⁻¹) = 1 / 2 by field_simp] at this
  linarith

end ArtinSoluble.Estermann
