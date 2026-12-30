import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ResidueClassEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.GaussNormProducts

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical

section
variable {C : Type} [NormedField C]

theorem ratGaussNorm_nonneg (r : RatFunc C) (a : C) (ρ : ℝ) : 0 ≤ gv r a ρ :=
  div_nonneg (polyGaussNorm_nonneg _ _ _) (polyGaussNorm_nonneg _ _ _)

theorem ratFunc_gaussNorm_pos {r : RatFunc C} (hr : r ≠ 0) (a : C) {ρ : ℝ} (h : 0 < ρ) : 0 < gv r a ρ :=
  div_pos (polyGaussNorm_pos (RatFunc.num_ne_zero hr) a h) (polyGaussNorm_pos r.denom_ne_zero a h)

theorem ratFunc_gaussNorm_zero (a : C) (ρ : ℝ) : gv (0 : RatFunc C) a ρ = 0 := by simp [gv, polynomial_gaussNorm_zero]

theorem ratGaussNorm_div (p : C[X]) {q : C[X]} (hq : q ≠ 0) (a : C) {ρ : ℝ} (h : 0 < ρ) :
    gv (algebraMap C[X] (RatFunc C) p / algebraMap C[X] (RatFunc C) q) a ρ = gp p a ρ / gp q a ρ := by
  rw [gv, div_eq_div_iff (polyGaussNorm_pos (RatFunc.denom_ne_zero _) a h).ne' (polyGaussNorm_pos hq a h).ne', ← polynomial_gaussNorm_mul, ← polynomial_gaussNorm_mul,
    (RatFunc.num_mul_eq_mul_denom_iff hq).2 rfl]

theorem ratGaussNorm_algebraMap (p : C[X]) (a : C) (ρ : ℝ) : gv (algebraMap C[X] (RatFunc C) p) a ρ = gp p a ρ := by
  simp [gv, polynomial_gaussNorm_one]

theorem ratFunc_gaussNorm_mul (r s : RatFunc C) (a : C) {ρ : ℝ} (h : 0 < ρ) : gv (r * s) a ρ = gv r a ρ * gv s a ρ := by
  rw [gv, gv, gv, div_mul_div_comm, ← polynomial_gaussNorm_mul, ← polynomial_gaussNorm_mul, div_eq_div_iff (polyGaussNorm_pos (RatFunc.denom_ne_zero _) a h).ne'
    (polyGaussNorm_pos (mul_ne_zero r.denom_ne_zero s.denom_ne_zero) a h).ne', ← polynomial_gaussNorm_mul, ← polynomial_gaussNorm_mul, RatFunc.num_denom_mul]

theorem ratGaussNorm_neg (r : RatFunc C) (a : C) {ρ : ℝ} (h : 0 < ρ) : gv (-r) a ρ = gv r a ρ := by
  rw [gv, gv, div_eq_div_iff (polyGaussNorm_pos (RatFunc.denom_ne_zero _) a h).ne'
    (polyGaussNorm_pos r.denom_ne_zero a h).ne', ← polynomial_gaussNorm_mul, RatFunc.num_denom_neg, polynomial_gaussNorm_mul, polyGaussNorm_neg]

theorem ratFunc_gaussNorm_inv (r : RatFunc C) (a : C) {ρ : ℝ} (h : 0 < ρ) : gv r⁻¹ a ρ = (gv r a ρ)⁻¹ := by
  by_cases hr : r = 0
  · simp [hr, ratFunc_gaussNorm_zero]
  · have h1 : gv (1 : RatFunc C) a ρ = 1 := by simp [gv, polynomial_gaussNorm_one]
    exact eq_inv_of_mul_eq_one_left (by rw [← ratFunc_gaussNorm_mul _ _ _ h, inv_mul_cancel₀ hr, h1])

theorem continuousAt_ratGaussNorm (r : RatFunc C) (a : C) {ρ : ℝ} (h : 0 < ρ) : ContinuousAt (gv r a) ρ :=
  (continuous_polyGaussNorm _ a).continuousAt.div (continuous_polyGaussNorm _ a).continuousAt (polyGaussNorm_pos r.denom_ne_zero a h).ne'

theorem denom_root_notMem_of_np {r : RatFunc C} {A : Set C} (h : HasNoPoleOn r A) : ∀ z ∈ r.denom.roots, z ∉ A :=
  fun z hz hA => h z hA (isRoot_of_mem_roots hz)

theorem dg_ball_eq_dg_closedBall {r : RatFunc C} {a : C} {σ ρ : ℝ} (h : σ < ρ)
    (hf : ∀ z ∈ r.num.roots + r.denom.roots, z ∉ ball a ρ \ closedBall a σ) :
    dg r (ball a ρ) = dg r (closedBall a σ) := by
  rw [dg, dg, roots_filter_ball_eq_closedBall h fun z hz => hf z (Multiset.mem_add.2 (.inl hz)),
    roots_filter_ball_eq_closedBall h fun z hz => hf z (Multiset.mem_add.2 (.inr hz))]

theorem ratGaussNorm_annulus_bounds (r : RatFunc C) (a : C) {σ ρ : ℝ} (h0 : 0 < σ) (h : σ < ρ)
    (hf : ∀ z ∈ r.denom.roots, z ∉ ball a ρ \ closedBall a σ) :
    gv r a σ * (ρ / σ) ^ dg r (closedBall a σ) ≤ gv r a ρ ∧ gv r a ρ ≤ gv r a σ * (ρ / σ) ^ dg r (ball a ρ) := by
  have hq : 0 < ρ / σ := div_pos (h0.trans h) h0
  rw [gv, gv, dg, dg, zpow_sub₀ hq.ne', zpow_sub₀ hq.ne', zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
    roots_filter_ball_eq_closedBall h hf, div_mul_div_comm, div_mul_div_comm, ← polyGaussNorm_annulus_eq h0 h hf]
  exact ⟨div_le_div_of_nonneg_right (polyGaussNorm_mul_pow_le _ a h0 h.le) (polyGaussNorm_nonneg _ _ _),
    div_le_div_of_nonneg_right (polyGaussNorm_le_mul_pow _ a h0 h.le) (polyGaussNorm_nonneg _ _ _)⟩

theorem ratGaussNorm_annulus_eq {r : RatFunc C} {a : C} {σ ρ : ℝ} (h0 : 0 < σ) (h : σ < ρ)
    (hf : ∀ z ∈ r.num.roots + r.denom.roots, z ∉ ball a ρ \ closedBall a σ) :
    gv r a ρ = gv r a σ * (ρ / σ) ^ dg r (closedBall a σ) := by
  have := ratGaussNorm_annulus_bounds r a h0 h fun z hz => hf z (Multiset.mem_add.2 (.inr hz))
  rw [dg_ball_eq_dg_closedBall h hf] at this
  exact le_antisymm this.2 this.1

theorem eventually_notMem_annulus (s : Multiset C) (a : C) (σ : ℝ) : ∀ᶠ ρ in 𝓝 σ,
    (∀ z ∈ s, z ∉ ball a ρ \ closedBall a σ) ∧ ∀ z ∈ s, z ∉ ball a σ \ closedBall a ρ := by
  simp only [← Multiset.mem_toFinset]
  refine ((eventually_all_finset _).2 fun z _ => ?_).and ((eventually_all_finset _).2 fun z _ => ?_)
  · by_cases hz : z ∈ closedBall a σ
    · exact .of_forall fun _ h => h.2 hz
    · exact (eventually_lt_nhds (not_le.1 hz)).mono fun ρ h1 h2 => h1.not_gt h2.1
  · by_cases hz : z ∈ ball a σ
    · exact (eventually_gt_nhds hz).mono fun ρ h1 h2 => h2.2 h1.le
    · exact .of_forall fun _ h => hz h.1

variable [IsUltrametricDist C]

theorem ratGaussNorm_center_congr (r : RatFunc C) {a b : C} {ρ : ℝ} (h : ‖b - a‖ ≤ ρ) : gv r b ρ = gv r a ρ := by
  rw [gv, gv, polyGaussNorm_center_congr _ h, polyGaussNorm_center_congr _ h]

variable [IsAlgClosed C]

theorem norm_ev_le_ratGaussNorm {r : RatFunc C} {a t : C} {ρ : ℝ} (h : ‖t - a‖ ≤ ρ) (hz : ∀ z ∈ r.denom.roots, ρ ≤ ‖t - z‖) :
    ‖ev r t‖ ≤ gv r a ρ := by
  rw [ev_def, norm_div, norm_eval_eq_polyGaussNorm _ h hz]
  exact div_le_div_of_nonneg_right (norm_eval_le_polyGaussNorm _ h) (polyGaussNorm_nonneg _ _ _)

theorem norm_ev_le_ratGaussNorm_on_ball {r : RatFunc C} {a : C} {ρ : ℝ} (h : HasNoPoleOn r (ball a ρ)) : ∀ t ∈ ball a ρ, ‖ev r t‖ ≤ gv r a ρ := by
  intro t ht
  refine norm_ev_le_ratGaussNorm (mem_ball_iff_norm.1 ht).le fun z hz => ?_
  have := denom_root_notMem_of_np h z hz
  rwa [IsUltrametricDist.ball_eq_of_mem ht, mem_ball_iff_norm', not_lt] at this

theorem norm_ev_eq_ratGaussNorm_generic (r : RatFunc C) (a : C) {c : C} (hc : c ≠ 0) {F : Finset C}
    (hF : (r.num.roots + r.denom.roots).toFinset ⊆ F) :
    HasNoPoleOn r (DiscLessResidueDiscs a c F) ∧ ∀ t ∈ DiscLessResidueDiscs a c F, ‖ev r t‖ = gv r a ‖c‖ := by
  have h1 : ∀ t ∈ DiscLessResidueDiscs a c F, ‖r.num.eval t‖ = gp r.num a ‖c‖ := fun t ht =>
    norm_eval_eq_polyGaussNorm _ ht.1 fun z hz => ht.2 z (hF (Multiset.mem_toFinset.2 (Multiset.mem_add.2 (.inl hz))))
  have h2 : ∀ t ∈ DiscLessResidueDiscs a c F, ‖r.denom.eval t‖ = gp r.denom a ‖c‖ := fun t ht =>
    norm_eval_eq_polyGaussNorm _ ht.1 fun z hz => ht.2 z (hF (Multiset.mem_toFinset.2 (Multiset.mem_add.2 (.inr hz))))
  exact ⟨fun t ht => norm_pos_iff.1 (h2 t ht ▸ polyGaussNorm_pos r.denom_ne_zero a (norm_pos_iff.2 hc)),
    fun t ht => by rw [ev_def, norm_div, h1 t ht, h2 t ht, gv]⟩

theorem ratGaussNorm_sub_le_max (r s : RatFunc C) (a : C) {c : C} (hc : c ≠ 0) :
    gv (r - s) a ‖c‖ ≤ max (gv r a ‖c‖) (gv s a ‖c‖) := by
  obtain ⟨t, ht⟩ := nonempty_Ci_of_ne_zero a hc ((r.num.roots + r.denom.roots).toFinset ∪ (s.num.roots + s.denom.roots).toFinset ∪
    ((r - s).num.roots + (r - s).denom.roots).toFinset)
  have h1 := norm_ev_eq_ratGaussNorm_generic r a hc (Finset.subset_union_left.trans Finset.subset_union_left) |>.imp (· t ht) (· t ht)
  have h2 := norm_ev_eq_ratGaussNorm_generic s a hc (Finset.subset_union_right.trans Finset.subset_union_left) |>.imp (· t ht) (· t ht)
  have h3 := (norm_ev_eq_ratGaussNorm_generic (r - s) a hc Finset.subset_union_right).2 t ht
  rw [← h3, ← h1.2, ← h2.2, ev_sub h1.1 h2.1]
  simpa using norm_sub_le_max_norm_sub (ev r t) 0 (ev s t)

theorem ratGaussNorm_add_le_max (r s : RatFunc C) (a : C) {c : C} (hc : c ≠ 0) :
    gv (r + s) a ‖c‖ ≤ max (gv r a ‖c‖) (gv s a ‖c‖) := by
  simpa [ratGaussNorm_neg s a (norm_pos_iff.2 hc)] using ratGaussNorm_sub_le_max r (-s) a hc

theorem ratGaussNorm_eq_of_sub_lt {r s : RatFunc C} {a c : C} (hc : c ≠ 0) (h : gv (r - s) a ‖c‖ < gv r a ‖c‖) :
    gv r a ‖c‖ = gv s a ‖c‖ := by
  have h1 := ratGaussNorm_sub_le_max r (r - s) a hc
  have h2 := ratGaussNorm_add_le_max (r - s) s a hc
  rw [sub_sub_cancel, max_eq_left h.le] at h1
  rw [sub_add_cancel] at h2
  exact le_antisymm ((le_max_iff.1 h2).resolve_left h.not_ge) h1

theorem ratGaussNorm_rouche (hw : ∃ w : C, 0 < ‖w‖ ∧ ‖w‖ < 1) {r s : RatFunc C} {a c : C} (hc : c ≠ 0)
    (h : gv (r - s) a ‖c‖ < gv r a ‖c‖) :
    dg r (ball a ‖c‖) = dg s (ball a ‖c‖) ∧ dg r (closedBall a ‖c‖) = dg s (closedBall a ‖c‖) := by
  have hc' := norm_pos_iff.2 hc
  have e0 := ratGaussNorm_eq_of_sub_lt hc h
  obtain ⟨l, u, ⟨hl, hu⟩, H⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (((continuousAt_ratGaussNorm _ a hc').eventually_lt (continuousAt_ratGaussNorm _ a hc') h).and
      ((eventually_notMem_annulus (r.num.roots + r.denom.roots) a ‖c‖).and (eventually_notMem_annulus (s.num.roots + s.denom.roots) a ‖c‖)))
  constructor
  · obtain ⟨d, d1, d2⟩ := norm_between hw (le_max_left 0 l) (max_lt hc' hl)
    have d0 : 0 < ‖d‖ := (le_max_left 0 l).trans_lt d1
    obtain ⟨k, ⟨-, k1⟩, -, k2⟩ := H ⟨(le_max_right 0 l).trans_lt d1, d2.trans hu⟩
    rw [ratGaussNorm_annulus_eq d0 d2 k1, ratGaussNorm_annulus_eq d0 d2 k2, ← ratGaussNorm_eq_of_sub_lt (norm_pos_iff.1 d0) k] at e0
    rw [dg_ball_eq_dg_closedBall d2 k1, dg_ball_eq_dg_closedBall d2 k2]
    exact zpow_right_injective₀ (div_pos hc' d0) ((one_lt_div d0).2 d2).ne'
      (mul_left_cancel₀ ((ratGaussNorm_nonneg _ _ _).trans_lt k).ne' e0)
  · obtain ⟨d, d1, d2⟩ := norm_between hw hc'.le hu
    have d0 : 0 < ‖d‖ := hc'.trans d1
    obtain ⟨k, ⟨k1, -⟩, k2, -⟩ := H ⟨hl.trans d1, d2⟩
    have e := ratGaussNorm_eq_of_sub_lt (norm_pos_iff.1 d0) k
    rw [ratGaussNorm_annulus_eq hc' d1 k1, ratGaussNorm_annulus_eq hc' d1 k2, ← e0] at e
    exact zpow_right_injective₀ (div_pos d0 hc') ((one_lt_div hc').2 d1).ne'
      (mul_left_cancel₀ ((ratGaussNorm_nonneg _ _ _).trans_lt h).ne' e)

end

theorem gaussNormOnDisc_holds : GaussNormOnDisc := fun p _ _ _ _ _ _ _ hp a _ hc =>
  ⟨fun F => ⟨nonempty_Ci_of_ne_zero a hc F, isOpen_Ci_of_ne_zero a hc F⟩, fun r =>
    ⟨⟨_, norm_ev_eq_ratGaussNorm_generic r a hc subset_rfl⟩, norm_ev_le_ratGaussNorm_on_ball, fun _ h => ratGaussNorm_rouche (ac_small p hp) hc h,
      fun _ h hn => ratGaussNorm_annulus_bounds r a (norm_pos_iff.2 hc) h (denom_root_notMem_of_np hn)⟩⟩

end ProPGrothendieck.SurfaceActionLimitTower.A
