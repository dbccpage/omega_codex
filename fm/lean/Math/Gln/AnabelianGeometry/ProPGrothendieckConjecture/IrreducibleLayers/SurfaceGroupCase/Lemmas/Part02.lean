import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CohomologyStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SuccessiveApproximation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions

noncomputable section
namespace ProPGrothendieck.IR
open Filter Topology MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [hp : Fact p.Prime]
theorem summable_prod_geometric_pow {n : ℕ} (r : Fin n → ℝ) (h : ∀ i, 0 ≤ r i ∧ r i < 1) : Summable fun d : Fin n → ℕ => ∏ i, r i ^ d i := by
  induction n with
  | zero => exact .of_finite
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => ℕ).summable_iff]
    convert (summable_geometric_of_lt_one (h 0).1 (h 0).2).mul_of_nonneg (ih _ fun i => h i.succ) (fun _ => pow_nonneg (h 0).1 _) fun _ => Finset.prod_nonneg fun i _ => pow_nonneg (h _).1 _ using 2
    simp [Fin.prod_univ_succ, Fin.consEquiv]
section
variable {z : ℕ → ℂ_[p]} (h1 : ∀ k, ‖z k‖ < 1) (h2 : Tendsto (‖z ·‖) atTop (𝓝 1))
include h1 h2
theorem coeff_eq_zero_of_hasSum_zero_of_compact₂ {K : Set ℂ_[p]} (hK : IsCompact K) (a : ℕ → ℂ_[p]) (m : ∀ n, a n ∈ K) (h : ∀ k, HasSum (fun n => a n * z k ^ n) 0) : a = 0 := by
  classical
  obtain ⟨x, xm, hx⟩ := (hK.closure_of_subset (Set.range_subset_iff.2 m)).exists_isMaxOn (Set.range_nonempty a).closure continuous_norm.continuousOn
  have le n : ‖a n‖ ≤ ‖x‖ := hx (subset_closure ⟨n, rfl⟩)
  by_contra a0
  have x0 : 0 < ‖x‖ := norm_pos_iff.2 fun e => a0 (funext fun n => norm_le_zero_iff.1 (by simpa [e] using le n))
  have ex : ∃ n, ‖x‖ ≤ ‖a n‖ := by
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.1 xm _ x0
    have := IsUltrametricDist.norm_add_le_max (x - a n) (a n)
    rw [sub_add_cancel, le_max_iff, ← dist_eq_norm] at this
    exact ⟨n, this.resolve_left hn.not_ge⟩
  have t : Tendsto (fun k => ‖x‖ * ‖z k‖ ^ (Nat.find ex + 1)) atTop (𝓝 ‖x‖) := by simpa using (h2.pow _).const_mul ‖x‖
  obtain ⟨k, k0, hk⟩ := ((h2.eventually_const_lt one_pos).and ((eventually_all_finset (Finset.range (Nat.find ex))).2 fun n l =>
    t.eventually_const_lt (not_le.1 (Nat.find_min ex (Finset.mem_range.1 l))))).exists
  have := IsUltrametricDist.norm_tsum_le_of_forall_le (f := fun n => if n = Nat.find ex then 0 else a n * z k ^ n) (C := ‖x‖ * ‖z k‖ ^ (Nat.find ex + 1)) fun n => by
    split_ifs with e
    · rw [norm_zero]; positivity
    rw [norm_mul, norm_pow]
    rcases lt_or_gt_of_ne e with l | l
    · exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ k0.le (h1 k).le)).trans (hk n (Finset.mem_range.2 l)).le
    · exact mul_le_mul (le n) (pow_le_pow_of_le_one k0.le (h1 k).le l) (by positivity) x0.le
  rw [(hasSum_ite_sub_hasSum (h k) _).tsum_eq, zero_sub, norm_neg, norm_mul, norm_pow, pow_succ, ← mul_assoc] at this
  exact ((mul_lt_of_lt_one_right (by positivity) (h1 k)).trans_le (mul_le_mul_of_nonneg_right (Nat.find_spec ex) (by positivity))).not_ge this
theorem coeff_eq_zero_of_hasSum_zero_of_compact {n : ℕ} {K : Set ℂ_[p]} (hK : IsCompact K) (a : (Fin n → ℕ) → ℂ_[p]) (m : ∀ d, a d ∈ K) (h : ∀ k : Fin n → ℕ, HasSum (fun d => a d * ∏ i, z (k i) ^ d i) 0) : a = 0 := by
  induction n with
  | zero => exact funext fun d => by simpa [Unique.eq_default d] using (hasSum_unique _).unique (h d)
  | succ n ih =>
    obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    funext d
    rw [← Fin.cons_self_tail d]
    refine congrFun (ih (fun e => a (Fin.cons (d 0) e)) (fun _ => m _) fun k => ?_) _
    have := isCompact_iff_compactSpace.1 hK
    have s := (summable_prod_geometric_pow _ fun i => ⟨norm_nonneg _, h1 (k i)⟩).mul_left C
    have b (e : Fin n → ℕ) (u : (Fin n → ℕ) → K) : ‖(u e).1 * ∏ i, z (k i) ^ e i‖ ≤ C * ∏ i, ‖z (k i)‖ ^ e i := by
      simp only [norm_mul, norm_prod, norm_pow]
      exact mul_le_mul_of_nonneg_right (hC _ (u e).2) (by positivity)
    have s' (j : ℕ) := (Summable.of_norm_bounded s fun e => b e fun e => ⟨_, m (Fin.cons j e)⟩).hasSum
    have := coeff_eq_zero_of_hasSum_zero_of_compact₂ h1 h2 (isCompact_range (continuous_tsum (fun _ => by fun_prop) s b)) _ (fun j => ⟨fun e => ⟨_, m (Fin.cons j e)⟩, rfl⟩) fun l =>
      (((Fin.consEquiv fun _ => ℕ).hasSum_iff.2 (h (Fin.cons l k))).prod_fiberwise fun j => by
        refine Eq.subst (motive := (HasSum · _)) (funext fun e => ?_) ((s' j).mul_right (z l ^ j))
        simp [Fin.prod_univ_succ, Fin.consEquiv, mul_assoc, mul_comm (z l ^ j)])
    exact Eq.subst (motive := HasSum _) (congrFun this (d 0)) (s' (d 0))
end
theorem exists_continuous_eval_hasSum {I : Type} [Fintype I] (w : I → ℂ_[p]) (h : ∀ i, ‖w i‖ < 1) : ∃ ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p], Continuous ev ∧ (∀ i, ev (X i) = w i) ∧
    ∀ f, HasSum (fun d => zC p (coeff d f) * ∏ i, w i ^ d i) (ev f) := by
  classical
  let e := Fintype.equivFin I
  have s : Summable fun d : I →₀ ℕ => ∏ i, ‖w i‖ ^ d i := by
    convert (Finsupp.equivFunOnFinite.trans (e.arrowCongr (.refl ℕ))).summable_iff.2 (summable_prod_geometric_pow _ fun i => ⟨norm_nonneg _, h (e.symm i)⟩) using 2 with d
    exact (e.symm.prod_comp _).symm
  have b (d) (f : MvPowerSeries I ℤ_[p]) : ‖zC p (coeff d f) * ∏ i, w i ^ d i‖ ≤ ∏ i, ‖w i‖ ^ d i := by
    simp only [norm_mul, norm_prod, norm_pow, SenTheoryCharts.norm_zC₂]
    exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)
  have n f := s.of_nonneg_of_le (fun _ => norm_nonneg _) (b · f)
  have cz : Continuous (zC p) := (AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂).continuous
  have mo d : ∑' t, zC p (coeff t (monomial d (1 : ℤ_[p]))) * ∏ i, w i ^ t i = ∏ i, w i ^ d i := by
    rw [tsum_eq_single d fun t l => by simp [coeff_monomial, l]]
    simp
  refine ⟨⟨⟨⟨fun f => ∑' d, zC p (coeff d f) * ∏ i, w i ^ d i, by simpa using mo 0⟩, fun f g => ?_⟩, by simp, fun f g => ?_⟩,
    continuous_tsum (fun d => (cz.comp (WithPiTopology.continuous_coeff _ d)).mul continuous_const) s b, fun i => (mo _).trans ?_, fun f => (n f).of_norm.hasSum⟩
  · have k (u v : (I →₀ ℕ) → ℂ_[p]) (a : Summable (‖u ·‖)) (b : Summable (‖v ·‖)) := a.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal b.of_norm (summable_mul_of_summable_norm a b)
    refine .trans (tsum_congr fun d => ?_) (k _ _ (n f) (n g)).symm
    rw [coeff_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x m => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m]
    simp only [map_mul, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    ring
  · simpa [add_mul] using (n f).of_norm.tsum_add (n g).of_norm
  · simp [Finsupp.single_apply]
theorem seriesVanishingAtTorsionPoints_holds : SeriesVanishingAtTorsionPoints := by
  intro p hp I J _ _ f c h d
  have := Fintype.ofFinite I
  let e := Fintype.equivFin I
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  choose μ hμ using fun k => HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ (k + 1))
  have h1 k : ‖μ k - 1‖ < 1 := by
    rw [SurfaceGroupOuterActions.C.norm_primitiveRoot_sub_one₂ (hμ k)]
    exact Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos (by simp) (mul_pos (by positivity) (sub_pos.2 p1)))
  have h2 : Tendsto (‖μ · - 1‖) atTop (𝓝 1) := by
    simp only [SurfaceGroupOuterActions.C.norm_primitiveRoot_sub_one₂ (hμ _)]
    simpa using (tendsto_const_nhds (x := (p : ℝ))).rpow (((tendsto_pow_atTop_atTop_of_one_lt p1).atTop_mul_const (sub_pos.2 p1)).const_div_atTop (-1)) (.inl (by positivity))
  have cz : Continuous (zC p) := (AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂).continuous
  let E := Finsupp.equivFunOnFinite.trans (e.arrowCongr (.refl ℕ))
  have := coeff_eq_zero_of_hasSum_zero_of_compact h1 h2 (isCompact_range (f := fun u : J → ℤ_[p] => ∑ j, c j * zC p (u j)) (by fun_prop)) (fun t => ∑ j, c j * zC p (coeff (E.symm t) (f j))) (fun _ => ⟨_, rfl⟩) fun k => by
    obtain ⟨ev, a, b, s⟩ := exists_continuous_eval_hasSum _ fun i => h1 (k (e i))
    rw [← h ev a ⟨Finset.univ.sup k + 1, fun i => by
      rw [b, add_sub_cancel]
      exact (hμ _).pow_eq_one_iff_dvd _ |>.2 (pow_dvd_pow _ (Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ _))))⟩, ← E.hasSum_iff]
    refine Eq.subst (motive := (HasSum · _)) (funext fun t => ?_) (hasSum_sum fun j _ => (s (f j)).mul_left (c j))
    simp only [Function.comp, E.symm_apply_apply, Finset.sum_mul, mul_assoc, ← e.prod_comp]
    simp [E]
  simpa using congrFun this (E d)
end ProPGrothendieck.IR
