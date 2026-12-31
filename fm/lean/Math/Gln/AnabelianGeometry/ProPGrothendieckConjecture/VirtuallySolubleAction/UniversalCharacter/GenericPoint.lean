import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.PowerSeriesTranslation
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open MvPowerSeries Filter Topology ProPGrothendieck.IR
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [hp : Fact p.Prime] {I : Type} [Fintype I]
theorem exists_norm_le_one_far_from_finset₂ (R : Finset ℂ_[p]) : ∃ t, ‖t‖ ≤ 1 ∧ ∀ r ∈ R, ∀ s, ‖s - r‖ ≤ max 1 ‖s‖ * ‖t - r‖ := by
  classical
  let S := insert 0 (R.filter (‖·‖ ≤ 1))
  have hS : ∀ r ∈ S, ‖r‖ ≤ 1 := by simp [S]
  have d : 0 < (∏ r ∈ S, (Polynomial.X - Polynomial.C r)).degree := by
    rw [Polynomial.degree_prod]; simp [S, Finset.card_pos]
  obtain ⟨t, h⟩ := IsAlgClosed.exists_root (∏ r ∈ S, (Polynomial.X - Polynomial.C r) - Polynomial.C 1) (by rw [Polynomial.degree_sub_C d]; exact d.ne')
  have h : ∏ r ∈ S, ‖t - r‖ = 1 := by rw [← norm_prod]; simpa [Polynomial.eval_prod] using congrArg norm (sub_eq_zero.1 ((Polynomial.eval_sub ..).symm.trans h))
  have m : ∀ a b : ℂ_[p], ‖b‖ < ‖a‖ → ‖a - b‖ = ‖a‖ := fun a b o => by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using o.ne'), norm_neg, max_eq_left o.le]
  have u : ∀ a b : ℂ_[p], ‖a - b‖ ≤ max ‖a‖ ‖b‖ := fun a b => by simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)
  have t1 : ‖t‖ ≤ 1 := not_lt.1 fun o => by
    rw [Finset.prod_congr rfl fun r a => m t r ((hS r a).trans_lt o), Finset.prod_const] at h
    exact (one_lt_pow₀ o (Finset.card_ne_zero.2 (Finset.insert_nonempty ..))).ne' h
  refine ⟨t, t1, fun r a s => (u s r).trans ?_⟩
  rcases le_or_gt ‖r‖ 1 with b | b
  · have c : r ∈ S := by simp [S, a, b]
    have : 1 ≤ ‖t - r‖ := by
      rw [← h, ← Finset.mul_prod_erase _ _ c]
      exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun x o => (u _ _).trans (max_le t1 (hS x (Finset.mem_of_mem_erase o))))
    exact (max_le (le_max_right ..) (le_max_of_le_left b)).trans (le_mul_of_one_le_right (by positivity) this)
  · rw [norm_sub_rev t, m r t (t1.trans_lt b)]
    exact max_le ((le_max_right ..).trans (le_mul_of_one_le_right (by positivity) b.le)) (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..))
theorem exists_norm_eval_line_le (T : Finset (MvPolynomial I ℂ_[p])) (a u : I → ℂ_[p]) : ∃ t : ℂ_[p], ‖t‖ ≤ 1 ∧ ∀ P ∈ T, ∀ s : ℂ_[p], ‖P.eval (a + s • u)‖ ≤ max 1 ‖s‖ ^ P.totalDegree * ‖P.eval (a + t • u)‖ := by
  classical
  let Q (P : MvPolynomial I ℂ_[p]) := MvPolynomial.aeval (fun i => Polynomial.C (u i) * Polynomial.X + Polynomial.C (a i)) P
  have e : ∀ P s, MvPolynomial.eval (a + s • u) P = (Q P).eval s := fun P s => by
    induction P using MvPolynomial.induction_on with
    | C => simp [Q]
    | add _ _ b c => simp only [Q, map_add, Polynomial.eval_add, b, c]
    | mul_X _ i b => simp only [Q, map_mul, Polynomial.eval_mul, b]; simp [add_comm, mul_comm s]
  obtain ⟨t, t1, h⟩ := exists_norm_le_one_far_from_finset₂ (T.biUnion fun P => (Q P).roots.toFinset)
  refine ⟨t, t1, fun P m s => ?_⟩
  have d : (Q P).roots.card ≤ P.totalDegree := (Polynomial.card_roots' _).trans ((MvPolynomial.aeval_natDegree_le P le_rfl _ fun _ => Polynomial.natDegree_linear_le).trans_eq (mul_one _))
  have k : ∀ M : Multiset ℂ_[p], (∀ r ∈ M, ‖s - r‖ ≤ max 1 ‖s‖ * ‖t - r‖) → ‖(M.map (s - ·)).prod‖ ≤ max 1 ‖s‖ ^ M.card * ‖(M.map (t - ·)).prod‖ := fun M => by
    induction M using Multiset.induction with
    | empty => simp
    | cons r M i =>
      intro o
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul (t - r), pow_succ', mul_mul_mul_comm _ (_ ^ _)]
      exact norm_mul_le_of_le (o r (by simp)) (i fun x y => o x (by simp [y]))
  rw [e, e, (IsAlgClosed.splits (Q P)).eval_eq_prod_roots, (IsAlgClosed.splits (Q P)).eval_eq_prod_roots, norm_mul, norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((k _ fun r o => h r (Finset.mem_biUnion.2 ⟨P, m, Multiset.mem_toFinset.2 o⟩) s).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_left ..) d) (norm_nonneg _))) (norm_nonneg _)
theorem exists_common_norm_eval_ge {J : Type} (T : Finset J) (P : J → MvPolynomial I ℂ_[p]) (a : I → ℂ_[p]) {r : ℝ} (r0 : 0 ≤ r) (w : J → I → ℂ_[p]) (h : ∀ j, ‖w j - a‖ ≤ r) : ∃ z, ‖z - a‖ ≤ r ∧ ∀ j ∈ T, ‖(P j).eval (w j)‖ ≤ ‖(P j).eval z‖ := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨a, by simpa, by simp⟩
  | insert j T _ i =>
    obtain ⟨z, b, c⟩ := i
    obtain ⟨t, t1, k⟩ := exists_norm_eval_line_le ((insert j T).image P) z (w j - z)
    refine ⟨z + t • (w j - z), ?_, Finset.forall_mem_insert .. |>.2 ⟨by simpa using k (P j) (by simp) 1, fun l m => (c l m).trans (by simpa using k (P l) (Finset.mem_image_of_mem _ (by simp [m])) 0)⟩⟩
    rw [add_sub_right_comm]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le b ((norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) t1).trans ?_)))
    rw [← dist_eq_norm]; exact (IsUltrametricDist.dist_triangle_max _ a _).trans (max_le (by rw [dist_eq_norm]; exact h j) (by rwa [dist_comm, dist_eq_norm]))
variable {E : (I → ℂ_[p]) → MvPowerSeries I ℤ_[p] → ℂ_[p]} (hE : ∀ z, ‖z‖ < 1 → ∀ f, HasSum (fun d => zC p (coeff d f) * ∏ i, z i ^ d i) (E z f))
include hE
theorem mvPowerSeries_exists_mvPolynomial_approx (f : MvPowerSeries I ℤ_[p]) (N : ℕ) : ∃ P : MvPolynomial I ℂ_[p], P.totalDegree ≤ N ∧ ∀ ε > 0, ∀ᶠ g in 𝓝 f, ∀ z, ‖z‖ < 1 → ‖E z g - P.eval z‖ ≤ max ε (‖z‖ ^ N) := by
  classical
  let S := (Finsupp.finite_of_degree_le (σ := I) N).toFinset
  refine ⟨∑ d ∈ S, MvPolynomial.monomial d (zC p (coeff d f)), MvPolynomial.totalDegree_finsetSum_le fun d m => (MvPolynomial.totalDegree_monomial_le ..).trans (show d.degree ≤ N by simpa [S] using m), fun ε e => ?_⟩
  have n : ∀ a, ‖zC p a‖ = ‖a‖ := fun a => norm_algebraMap' ℂ_[p] a.1
  filter_upwards [(eventually_all_finset S).2 fun d _ => ((WithPiTopology.continuous_coeff _ d).tendsto f).eventually (Metric.closedBall_mem_nhds _ e)] with g h z o
  have := (hE z o g).sub (hasSum_sum_of_ne_finset_zero (f := fun d => if d ∈ S then zC p (coeff d f) * ∏ i, z i ^ d i else 0) (s := S) fun _ m => if_neg m)
  rw [Finset.sum_congr rfl fun _ m => if_pos m] at this
  simp only [map_sum, MvPolynomial.eval_monomial, Finsupp.prod_pow]
  rw [← this.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun d => ?_
  have b : ‖∏ i, z i ^ d i‖ ≤ ‖z‖ ^ d.degree := by
    rw [norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) _)
  split_ifs with m
  · rw [← sub_mul, ← map_sub]
    exact le_max_of_le_left ((norm_mul_le_of_le ((n _).trans_le (by simpa [dist_eq_norm] using h d m)) (b.trans (pow_le_one₀ (norm_nonneg _) o.le))).trans_eq (mul_one _))
  · rw [sub_zero]
    exact le_max_of_le_right ((norm_mul_le_of_le ((n _).trans_le (PadicInt.norm_le_one _)) (b.trans (pow_le_pow_of_le_one (norm_nonneg _) o.le (le_of_lt (by simpa [S] using m))))).trans_eq (one_mul _))
theorem exists_near_eval_ne_zero₂ {f a z} (a1 : ‖a‖ < 1) (z1 : ‖z‖ < 1) (h : E z f ≠ 0) {r : ℝ} (r0 : 0 < r) : ∃ w, ‖w - a‖ ≤ r ∧ E w f ≠ 0 := by
  obtain ⟨c, c0, c1⟩ : ∃ c : ℂ_[p], max ‖a‖ ‖z‖ < ‖c‖ ∧ ‖c‖ < 1 := by
    obtain ⟨b, b0, b1⟩ := NormedField.exists_norm_lt_one ℂ_[p]
    obtain ⟨n, l, m⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (max_lt a1 z1)).eventually_lt_const b0).and (eventually_gt_atTop 0)).exists
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq b m
    rw [norm_pow] at l b1
    exact ⟨c, lt_of_pow_lt_pow_left₀ n (norm_nonneg _) l, (pow_lt_one_iff_of_nonneg (norm_nonneg _) m.ne').1 b1⟩
  set ρ := max ‖a‖ ‖z‖
  have ρ0 : 0 ≤ ρ := le_max_of_le_left (norm_nonneg a)
  have cp := ρ0.trans_lt c0
  have u : ‖z - a‖ ≤ ρ := by simpa [sub_eq_add_neg, ρ, or_comm] using IsUltrametricDist.norm_add_le_max z (-a)
  have v : ∀ s : ℂ_[p], ‖s‖ ≤ 1 → ‖a + s • (z - a)‖ ≤ ρ := fun s o => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_max_left ..) ((norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) o).trans u)))
  have : ∀ k : ℕ, ∃ s : ℂ_[p], ‖s‖ ≤ ‖c‖ ^ k ∧ E (a + s • (z - a)) f ≠ 0 := fun k => by
    induction k with
    | zero => exact ⟨1, by simp, by simpa⟩
    | succ k i =>
      obtain ⟨s, s1, e⟩ := i
      by_contra! o
      refine e (norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (r := ‖c‖⁻¹ * ρ) (by positivity) ((inv_mul_lt_one₀ cp).2 c0)) fun N => ?_))
      obtain ⟨P, d, q⟩ := mvPowerSeries_exists_mvPolynomial_approx hE f N
      have q : ∀ s : ℂ_[p], ‖s‖ ≤ 1 → ‖E (a + s • (z - a)) f - P.eval (a + s • (z - a))‖ ≤ ρ ^ N := fun s o => le_of_forall_pos_le_add fun ε e =>
        ((q ε e).self_of_nhds _ ((v s o).trans_lt (c0.trans c1))).trans (max_le (le_add_of_nonneg_left (by positivity)) ((pow_le_pow_left₀ (norm_nonneg _) (v s o) N).trans (le_add_of_nonneg_right e.le)))
      obtain ⟨t, t1, l⟩ := exists_norm_eval_line_le {P} a ((c * s) • (z - a))
      have b : ‖t * (c * s)‖ ≤ ‖c‖ ^ (k + 1) := (norm_mul_le_of_le t1 (norm_mul_le_of_le le_rfl s1)).trans_eq (by ring)
      have g : 1 ≤ ‖c‖⁻¹ := (one_le_inv₀ cp).2 c1.le
      have l := l P (by simp) c⁻¹
      have q' := q _ (b.trans (pow_le_one₀ cp.le c1.le))
      rw [o _ b, zero_sub, norm_neg] at q'
      rw [smul_smul, smul_smul, inv_mul_cancel_left₀ (norm_pos_iff.1 cp), norm_inv, max_eq_right g] at l
      rw [← sub_add_cancel (E _ f) (P.eval (a + s • (z - a))), mul_pow]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((q s (s1.trans (pow_le_one₀ cp.le c1.le))).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ g)))
        (l.trans (mul_le_mul (pow_le_pow_right₀ g d) q' (norm_nonneg _) (by positivity))))
  obtain ⟨k, l⟩ := exists_pow_lt_of_lt_one r0 c1
  obtain ⟨s, s1, e⟩ := this k
  exact ⟨_, by rw [add_sub_cancel_left]; exact (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (u.trans (c0.trans c1).le)).trans (s1.trans l.le)), e⟩
theorem mvPowerSeries_dense_interior_nonvanishing {K : Set (MvPowerSeries I ℤ_[p])} (c : IsCompact K) (h : ∀ f ∈ K, ∃ z, ‖z‖ < 1 ∧ E z f ≠ 0) : Dense (interior {z : I → ℂ_[p] | ‖z‖ ≤ 2⁻¹ → ∀ f ∈ K, E z f ≠ 0}) := by
  refine Metric.dense_iff.2 fun a r r0 => ?_
  rcases lt_or_ge 2⁻¹ ‖a‖ with o | o
  · exact ⟨a, Metric.mem_ball_self r0, mem_interior_iff_mem_nhds.2 (((continuous_norm.tendsto a).eventually_const_lt o).mono fun z u v => absurd u v.not_gt)⟩
  have r1 : 0 < min (r / 2) 2⁻¹ := by positivity
  have : ∀ f : K, ∃ (w : I → ℂ_[p]) (P : MvPolynomial I ℂ_[p]), ‖w - a‖ ≤ min (r / 2) 2⁻¹ ∧ P.eval w ≠ 0 ∧ ∀ᶠ g in 𝓝 f.1, ∀ z, ‖z‖ ≤ 2⁻¹ → ‖E z g - P.eval z‖ ≤ ‖P.eval w‖ / 2 := fun f => by
    obtain ⟨z, z1, e⟩ := h f f.2
    obtain ⟨w, w1, e⟩ := exists_near_eval_ne_zero₂ hE (a := a) (by linarith) z1 e r1
    have e0 : 0 < ‖E w f‖ / 3 := by positivity
    obtain ⟨N, l⟩ := exists_pow_lt_of_lt_one e0 (show (2⁻¹ : ℝ) < 1 by norm_num)
    obtain ⟨P, -, q⟩ := mvPowerSeries_exists_mvPolynomial_approx hE f N
    have q := (q _ e0).mono fun g u z (v : ‖z‖ ≤ 2⁻¹) => (u z (by linarith)).trans (max_le le_rfl ((pow_le_pow_left₀ (norm_nonneg _) v N).trans l.le))
    have := q.self_of_nhds w (by rw [← sub_add_cancel w a]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (w1.trans (min_le_right ..)) o))
    have := norm_sub_norm_le (E w f) (P.eval w)
    exact ⟨w, P, w1, norm_pos_iff.1 (by linarith), q.mono fun g u z v => (u z v).trans (by linarith)⟩
  choose w P w1 n q using this
  obtain ⟨T, t⟩ := c.elim_nhds_subcover' (fun f m => {g | _}) fun f m => q ⟨f, m⟩
  obtain ⟨z, z1, k⟩ := exists_common_norm_eval_ge T P a r1.le w w1
  refine ⟨z, mem_ball_iff_norm.2 ((z1.trans (min_le_left ..)).trans_lt (half_lt_self r0)), mem_interior_iff_mem_nhds.2 (((eventually_all_finset T).2 fun j m =>
    ((P j).continuous_eval.norm.tendsto z).eventually_const_lt ((half_lt_self (norm_pos_iff.2 (n j))).trans_le (k j m))).mono fun y u v g m e => ?_)⟩
  obtain ⟨j, l, b⟩ := Set.mem_iUnion₂.1 (t m)
  exact (u j l).not_ge (by simpa [e] using b y v)
omit hE in
theorem exists_continuous_injective_ringHom : ∃ e : MvPowerSeries I ℤ_[p] →+* ℂ_[p], Continuous e ∧ Function.Injective e := by
  have n : ∀ z : I → ℂ_[p], ‖z‖ < 1 ↔ ∀ i, ‖z i‖ < 1 := fun z => pi_norm_lt_iff one_pos
  obtain ⟨e₀, -⟩ := exists_continuous_eval_hasSum (p := p) (I := I) 0 (by simp)
  have := Nonempty.intro e₀
  choose! E c x s using fun (z : I → ℂ_[p]) h => exists_continuous_eval_hasSum z ((n z).1 h)
  have : CompactSpace (MvPowerSeries I ℤ_[p]) := Pi.compactSpace
  obtain ⟨z, a, b⟩ := (dense_iInter_of_isOpen (fun _ => isOpen_interior) fun k : (I →₀ ℕ) × ℕ => mvPowerSeries_dense_interior_nonvanishing (E := fun z => E z) s (K := {f | 1 / ((k.2 : ℝ) + 1) ≤ ‖coeff k.1 f‖})
    (isClosed_le continuous_const (WithPiTopology.continuous_coeff _ _).norm).isCompact fun f m => by
      by_contra! o
      have := seriesVanishingAtTorsionPoints_holds p I Unit (fun _ => f) 1 (fun e u _ => by
        have v := (n _).2 (norm_map_X_lt_one u)
        simpa [continuous_eval_mvPowerSeries_ext (c _ v) u (x _ v)] using o _ v) k.1
      have : ‖coeff k.1 f‖ = 0 := (norm_algebraMap' ℂ_[p] (coeff k.1 f).1).symm.trans (norm_eq_zero.2 (show zC p _ = 0 by simpa using this))
      exact Nat.one_div_pos_of_nat.not_ge (m.out.trans_eq this)).exists_mem_open Metric.isOpen_ball (Metric.nonempty_ball.2 (show (0 : ℝ) < 2⁻¹ by norm_num))
  replace b := mem_ball_zero_iff.1 b
  refine ⟨E z, c z (by linarith), (injective_iff_map_eq_zero _).2 fun f e => MvPowerSeries.ext fun d => by_contra fun o => ?_⟩
  obtain ⟨k, l⟩ := exists_nat_one_div_lt (K := ℝ) (norm_pos_iff.2 o)
  exact interior_subset (Set.mem_iInter.1 a (d, k)) b.le f l.le e
end ProPGrothendieck.VirtuallySolubleAction
