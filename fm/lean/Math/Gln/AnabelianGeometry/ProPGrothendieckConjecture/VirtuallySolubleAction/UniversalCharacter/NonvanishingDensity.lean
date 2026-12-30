import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.GenericPoint
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open MvPowerSeries Filter Topology ProPGrothendieck.IR
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [hp : Fact p.Prime] {I : Type} [Fintype I]
variable {T : Type} [TopologicalSpace T] {cf : T → (I →₀ ℕ) → ℂ_[p]} (cc : ∀ d, Continuous (cf · d)) (cb : ∀ f d, ‖cf f d‖ ≤ 1) {E : (I → ℂ_[p]) → T → ℂ_[p]} (hE : ∀ z, ‖z‖ < 1 → ∀ f, HasSum (fun d => cf f d * ∏ i, z i ^ d i) (E z f))
include cc cb hE
theorem exists_mvPolynomial_approx_eventually (f : T) (N : ℕ) : ∃ P : MvPolynomial I ℂ_[p], P.totalDegree ≤ N ∧ ∀ ε > 0, ∀ᶠ g in 𝓝 f, ∀ z, ‖z‖ < 1 → ‖E z g - P.eval z‖ ≤ max ε (‖z‖ ^ N) := by
  classical
  let S := (Finsupp.finite_of_degree_le (σ := I) N).toFinset
  refine ⟨∑ d ∈ S, MvPolynomial.monomial d (cf f d), MvPolynomial.totalDegree_finsetSum_le fun d m => (MvPolynomial.totalDegree_monomial_le ..).trans (show d.degree ≤ N by simpa [S] using m), fun ε e => ?_⟩
  filter_upwards [(eventually_all_finset S).2 fun d _ => ((cc d).tendsto f).eventually (Metric.closedBall_mem_nhds _ e)] with g h z o
  have := (hE z o g).sub (hasSum_sum_of_ne_finset_zero (f := fun d => if d ∈ S then cf f d * ∏ i, z i ^ d i else 0) (s := S) fun _ m => if_neg m)
  rw [Finset.sum_congr rfl fun _ m => if_pos m] at this
  simp only [map_sum, MvPolynomial.eval_monomial, Finsupp.prod_pow]
  rw [← this.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun d => ?_
  have b : ‖∏ i, z i ^ d i‖ ≤ ‖z‖ ^ d.degree := by
    rw [norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) _)
  split_ifs with m
  · rw [← sub_mul]
    exact le_max_of_le_left ((norm_mul_le_of_le (by simpa [dist_eq_norm] using h d m) (b.trans (pow_le_one₀ (norm_nonneg _) o.le))).trans_eq (mul_one _))
  · rw [sub_zero]
    exact le_max_of_le_right ((norm_mul_le_of_le (cb _ _) (b.trans (pow_le_pow_of_le_one (norm_nonneg _) o.le (le_of_lt (by simpa [S] using m))))).trans_eq (one_mul _))
theorem exists_near_eval_ne_zero {f a z} (a1 : ‖a‖ < 1) (z1 : ‖z‖ < 1) (h : E z f ≠ 0) {r : ℝ} (r0 : 0 < r) : ∃ w, ‖w - a‖ ≤ r ∧ E w f ≠ 0 := by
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
      obtain ⟨P, d, q⟩ := exists_mvPolynomial_approx_eventually cc cb hE f N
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
theorem dense_interior_nonvanishing_of_isCompact {K : Set (T)} (c : IsCompact K) (h : ∀ f ∈ K, ∃ z, ‖z‖ < 1 ∧ E z f ≠ 0) : Dense (interior {z : I → ℂ_[p] | ‖z‖ ≤ 2⁻¹ → ∀ f ∈ K, E z f ≠ 0}) := by
  refine Metric.dense_iff.2 fun a r r0 => ?_
  rcases lt_or_ge 2⁻¹ ‖a‖ with o | o
  · exact ⟨a, Metric.mem_ball_self r0, mem_interior_iff_mem_nhds.2 (((continuous_norm.tendsto a).eventually_const_lt o).mono fun z u v => absurd u v.not_gt)⟩
  have r1 : 0 < min (r / 2) 2⁻¹ := by positivity
  have : ∀ f : K, ∃ (w : I → ℂ_[p]) (P : MvPolynomial I ℂ_[p]), ‖w - a‖ ≤ min (r / 2) 2⁻¹ ∧ P.eval w ≠ 0 ∧ ∀ᶠ g in 𝓝 f.1, ∀ z, ‖z‖ ≤ 2⁻¹ → ‖E z g - P.eval z‖ ≤ ‖P.eval w‖ / 2 := fun f => by
    obtain ⟨z, z1, e⟩ := h f f.2
    obtain ⟨w, w1, e⟩ := exists_near_eval_ne_zero cc cb hE (a := a) (by linarith) z1 e r1
    have e0 : 0 < ‖E w f‖ / 3 := by positivity
    obtain ⟨N, l⟩ := exists_pow_lt_of_lt_one e0 (show (2⁻¹ : ℝ) < 1 by norm_num)
    obtain ⟨P, -, q⟩ := exists_mvPolynomial_approx_eventually cc cb hE f N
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
end ProPGrothendieck.VirtuallySolubleAction
