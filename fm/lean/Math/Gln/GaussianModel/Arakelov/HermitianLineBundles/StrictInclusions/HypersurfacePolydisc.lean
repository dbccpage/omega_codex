import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.MvPolynomial

namespace Arakelov.Analysis
open MvPolynomial Filter Finset Real Topology

theorem eventually_le_exp (C : ℝ) (k : ℕ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ m : ℕ in atTop, C * m ^ k ≤ exp (ε * m) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (((isLittleO_pow_exp_pos_mul_atTop k p).const_mul_left C).bound one_pos)] with m h
  exact (le_abs_self _).trans (by simpa only [norm_eq_abs, abs_exp, one_mul] using h)

theorem eval_smul {σ : Type} {f : MvPolynomial σ ℂ} {n} (h : f.IsHomogeneous n) (t : ℂ) (v : σ → ℂ) : eval (t • v) f = t ^ n * eval v f := by
  simp only [eval_eq, mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  exact sum_congr rfl fun m k => by rw [← h.degree_eq_sum_deg_support k]; ring

theorem exists_far (s : Finset ℂ) (m : ℕ) : ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ w, ‖w‖ = 1 → w ^ m = z → ∀ a ∈ s, 1 ≤ 2 * (#s + 1) * m * ‖w - a‖ := by
  by_contra! h
  choose w one pow a mem near using fun k : ℕ => h (.exp (arccos (k / (#s + 1)) * .I)) (by simp)
  obtain ⟨k, p, l, q, n, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := range (#s + 1)) (by simp) fun k _ => mem k
  have re {k} (p : k ∈ range (#s + 1)) : (k : ℝ) = (#s + 1) * (w k ^ m).re := by
    rw [pow, Complex.exp_ofReal_mul_I_re, cos_arccos (neg_one_lt_zero.le.trans (by positivity)) (div_le_one_of_le₀ (mod_cast (mem_range.1 p).le) (by positivity))]; field_simp
  have x : ‖w k ^ m - w l ^ m‖ ≤ m * (‖w k - a k‖ + ‖w l - a l‖) := by
    rw [← geom_sum₂_mul, norm_mul, norm_sub_rev (w l), e]
    exact mul_le_mul ((norm_sum_le ..).trans (by simp [one])) (norm_sub_le_norm_sub_add_norm_sub ..) (norm_nonneg _) m.cast_nonneg
  have y : 1 ≤ |(k - l : ℝ)| := Nat.pairwise_one_le_dist n
  rw [re p, re q, ← mul_sub, abs_mul, ← Complex.sub_re, abs_of_pos (Nat.cast_add_one_pos _)] at y
  have y := y.trans (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans x) (Nat.cast_add_one_pos _).le)
  linarith [near k, near l]

theorem exists_coset {n} {δ : MvPolynomial (Fin n) ℂ} (h : δ ≠ 0) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ z : Fin n → ℂ, (∀ j, ‖z j‖ = 1) ∧ ∀ w, w ^ m = z → 1 ≤ exp (ε * m) * ‖eval w δ‖ := by
  classical
  induction n generalizing ε with
  | zero =>
    obtain ⟨c, rfl⟩ := C_surjective _ δ
    filter_upwards [eventually_le_exp ‖c‖⁻¹ 0 p] with m l using ⟨1, by simp, fun _ _ => by grw [← l]; simp_all⟩
  | succ n ih =>
    set P := finSuccEquiv ℂ n δ
    have q : 0 < ε / (P.natDegree + 1) := by positivity
    filter_upwards [ih (δ := P.leadingCoeff) (by simpa [P]) q, eventually_le_exp (2 * (P.natDegree + 1)) (n + 1) q, eventually_gt_atTop 0] with m ⟨z, one, far⟩ big pos
    set s := (Fintype.piFinset fun j => (Polynomial.nthRoots m (z j)).toFinset).biUnion fun w => (P.map (eval w)).roots.toFinset with hs
    have card : #s + 1 ≤ (P.natDegree + 1) * m ^ n := by
      grw [hs, card_biUnion_le_card_mul _ _ P.natDegree fun _ _ => (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le),
        Fintype.card_piFinset, prod_le_pow_card _ _ m fun _ _ => (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots ..), card_univ, Fintype.card_fin]
      linarith [pow_pos pos n]
    obtain ⟨u, unit, hu⟩ := exists_far s m
    refine ⟨Fin.cons u z, Fin.cases unit one, Fin.consCases fun x w e => ?_⟩
    have ex : x ^ m = u := congr($e 0)
    have ew j : w j ^ m = z j := congr($e j.succ)
    have lead := far w (funext ew)
    have ne : eval w P.leadingCoeff ≠ 0 := fun e => by norm_num [e] at lead
    set E := exp (ε / (P.natDegree + 1) * m)
    have : 1 ≤ ((P.map (eval w)).roots.map fun a => E * ‖x - a‖).prod := Multiset.prod_induction _ _ (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl <|
      Multiset.forall_mem_map_iff.2 fun a r => by
        refine (hu x ((pow_eq_one_iff_of_nonneg (norm_nonneg _) pos.ne').1 (by rw [← norm_pow, ex, unit])) ex a
          (mem_biUnion.2 ⟨w, by simp [pos, ew], Multiset.mem_toFinset.2 r⟩)).trans ?_
        grw [← big, show (#s + 1 : ℝ) ≤ (P.natDegree + 1) * m ^ n from mod_cast card]; exact le_of_eq (by ring)
    refine (one_le_mul_of_one_le_of_one_le lead this).trans_eq ?_
    have sp := IsAlgClosed.splits (P.map (eval w))
    rw [eval_eq_eval_mv_eval', sp.eval_eq_prod_roots, Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ ne, Multiset.prod_map_mul, Multiset.map_const',
      Multiset.prod_replicate, ← sp.natDegree_eq_card_roots, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ ne, norm_mul, ← normHom_apply (Multiset.prod _),
      map_multiset_prod, show exp (ε * m) = E ^ (P.natDegree + 1) by rw [← exp_nat_mul]; push_cast; field_simp]
    simp; ring

theorem exists_root {y z : ℂ} {m : ℕ} (pos : 0 < m) (one : ‖z‖ = 1) (l : ‖y ^ m - z‖ ≤ 1 / 2) : ∃ w, ‖w‖ = 1 ∧ w ^ m = z ∧ ‖y - w‖ ≤ 3 * ‖y ^ m - z‖ := by
  have z0 : z ≠ 0 := by rintro rfl; simp at one
  have y0 : y ^ m ≠ 0 := fun e => by norm_num [e, one] at l
  have k := Complex.norm_log_one_add_half_le_self (z := (y ^ m - z) / z) (by simpa [one] using l)
  rw [one_add_div z0, add_sub_cancel, norm_div, one] at k
  obtain ⟨x, e, small⟩ : ∃ x : ℂ, x.exp ^ m = y ^ m / z ∧ ‖x‖ ≤ ‖(y ^ m / z).log‖ :=
    ⟨(y ^ m / z).log / m, by rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (mod_cast pos.ne'), Complex.exp_log (div_ne_zero y0 z0)],
      by simpa using div_le_self (norm_nonneg _) (Nat.one_le_cast.2 pos)⟩
  obtain ⟨w, rfl⟩ : ∃ w, y = w * x.exp := ⟨y / x.exp, by simp⟩
  have hw : w ^ m = z := by rw [mul_pow] at e; field_simp at e; exact e.symm
  have n : ‖w‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) pos.ne').1 (by rw [← norm_pow, hw, one])
  exact ⟨w, n, hw, by rw [← mul_sub_one, norm_mul, n]; linarith [Complex.norm_exp_sub_one_le (x := x) (by linarith)]⟩

theorem exists_fewer {n k} {δ : MvPolynomial (Fin (n + 1)) ℂ} (h : δ ≠ 0) (hom : δ.IsHomogeneous k) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ c : Fin n → ℂ, (∀ j, ‖c j‖ = 1) ∧ ∀ y, eval y δ = 0 → ∀ i, ‖y i‖ ^ m ≤ exp (ε * m) * ‖fun j => y j.succ ^ m - c j * y 0 ^ m‖ := by
  obtain ⟨K, lip⟩ := (AnalyticOnNhd.eval_mvPolynomial δ).contDiff.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 3)
  filter_upwards [exists_coset h (half_pos p), eventually_le_exp (3 * K + 3) 0 (half_pos p), eventually_gt_atTop 0] with m ⟨z, one, far⟩ big pos
  have z0 : z 0 ≠ 0 := fun e => by simpa [e] using one 0
  refine ⟨fun j => z j.succ / z 0, by simp [one], fun y zero i => ?_⟩
  set t := ‖fun j : Fin n => y j.succ ^ m - z j.succ / z 0 * y 0 ^ m‖
  have t0 : 0 ≤ t := norm_nonneg _
  have le : ∀ j, ‖y j ^ m - z j / z 0 * y 0 ^ m‖ ≤ t := Fin.cases (by simpa [z0]) (norm_le_pi_norm fun j : Fin n => y j.succ ^ m - z j.succ / z 0 * y 0 ^ m)
  rw [show exp (ε * m) = exp (ε / 2 * m) ^ 2 by rw [← exp_nat_mul]; ring_nf]
  generalize exp (ε / 2 * m) = E at *
  rw [pow_zero, mul_one] at big
  have E0 : 0 ≤ E := le_trans (by positivity) big
  suffices ‖y 0‖ ^ m ≤ (3 * K * E + 2) * t by
    have x := (norm_sub_norm_le ..).trans (le i)
    grw [← show 3 * K * E + 3 ≤ E ^ 2 by nlinarith [K.coe_nonneg]]
    simp [one] at x; linarith
  obtain l | l := le_or_gt (‖y 0‖ ^ m) (2 * t)
  · grw [l]; gcongr; simp; positivity
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (z 0 / y 0 ^ m) pos
  have y0 : 0 < ‖y 0‖ ^ m := by linarith
  have near j : ‖(u * y j) ^ m - z j‖ ≤ t / ‖y 0‖ ^ m := by
    have : y 0 ^ m ≠ 0 := by rwa [← norm_pos_iff, norm_pow]
    rw [show (u * y j) ^ m - z j = z 0 * (y j ^ m - z j / z 0 * y 0 ^ m) / y 0 ^ m by rw [mul_pow, hu]; field_simp]
    grw [norm_div, norm_mul, le]; simp [one]
  have half : t / ‖y 0‖ ^ m ≤ 1 / 2 := by field_simp; linarith
  choose w n e close using fun j => exists_root pos (one j) ((near j).trans half)
  have w1 : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonempty _).2 fun j => (n j).le
  have d : ‖u • y - w‖ ≤ 3 * (t / ‖y 0‖ ^ m) := (pi_norm_le_iff_of_nonempty _).2 fun j => (close j).trans (by grw [near])
  have x := lip.norm_sub_le (x := u • y) (y := w) (mem_closedBall_zero_iff.2 (by linarith [norm_sub_norm_le (u • y) w])) (by simp; linarith)
  have f := far w (funext e)
  rw [eval_smul hom, zero, mul_zero, zero_sub, norm_neg] at x
  grw [x, d] at f
  field_simp at f; linarith

end Arakelov.Analysis
