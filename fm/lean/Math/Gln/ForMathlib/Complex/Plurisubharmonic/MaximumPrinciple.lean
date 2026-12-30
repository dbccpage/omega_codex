import Gln.ForMathlib.Complex.Plurisubharmonic.Basic

open Filter Topology Set Metric InnerProductSpace

theorem InnerProductSpace.HarmonicAt.comp_analyticAt {h : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hh : HarmonicAt h (g z)) (hg : AnalyticAt ℂ g z) : HarmonicAt (h ∘ g) z := by
  obtain ⟨F, hF, eq⟩ := hh.exists_analyticAt_re_eq
  exact (harmonicAt_congr_nhds (eq.comp_tendsto hg.continuousAt)).1 (hF.comp hg).harmonicAt_re

namespace SeveralVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {w : E → EReal} {U : Set E} {z : E}

theorem PlurisubharmonicAt.ne_of_eventually_le {w : ℂ → EReal} {h : ℂ → ℝ} {z : ℂ} {b : ℝ}
    (hw : PlurisubharmonicAt w z) (hh : HarmonicAt h z) (neg : b < 0)
    (le : ∀ᶠ t in 𝓝 z, w t ≤ (h t + b * ‖t‖ ^ 2 : ℝ)) : w z ≠ (h z + b * ‖z‖ ^ 2 : ℝ) := by
  let H (t) := h (z + t) + b * (star z * (z + 2 * t)).re
  have hH : HarmonicAt H 0 := (HarmonicAt.comp_analyticAt (g := (z + ·)) (by simpa)
    (by fun_prop)).add (AnalyticAt.harmonicAt_re (by fun_prop)).const_smul
  have eq (t) : h (z + t) + b * ‖z + t‖ ^ 2 = H t + b * ‖t‖ ^ 2 := by
    simp [H, Complex.sq_norm, Complex.normSq_apply]
    ring
  have above : ∀ᶠ t in 𝓝 0, w (z + t) ≤ (H t + b * ‖t‖ ^ 2 : ℝ) := by
    simpa only [← map_add_left_nhds_zero z, eventually_map, eq] using le
  have centre : h z + b * ‖z‖ ^ 2 = H 0 := by simpa using eq 0
  simpa [centre] using hw.laplacianGE (z + ·) (by fun_prop) (add_zero z) H hH b neg above

namespace PlurisubharmonicOn

theorem lt_of_lt_on_frontier {w : ℂ → EReal} {h : ℂ → ℝ} {K : Set ℂ} {z : ℂ}
    (hw : PlurisubharmonicOn w K) (hK : IsCompact K) (hh : HarmonicOnNhd h K)
    (hlt : ∀ y ∈ frontier K, w y < h y) (hz : z ∈ K) : w z < h z := by
  let φ (b y) := h y + b * ‖y‖ ^ 2
  have subset := hK.isClosed.frontier_subset
  have near : ∀ᶠ b in 𝓝 0, ∀ y ∈ frontier K, w y < φ b y :=
    (hK.of_isClosed_subset isClosed_frontier subset).eventually_forall_of_forall_eventually
      fun y hy ↦ ((hw y (subset hy)).1.comp continuousAt_snd).eventually_lt_coe
        ((hh y (subset hy)).1.continuousAt.snd'.add (by fun_prop)) (by simpa [φ] using hlt y hy)
  obtain ⟨b, neg, lt⟩ := near.exists_lt
  by_contra! le
  replace le : φ b z ≤ w z := le.trans' <| EReal.coe_le_coe <|
    add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg neg.le (sq_nonneg _))
  have continuous (y) (hy : y ∈ K) : ContinuousAt (φ b) y :=
    (hh y hy).1.continuousAt.fun_add (by fun_prop)
  obtain ⟨y, hy, le : φ b y ≤ w y, a, eq, above⟩ :=
    hK.exists_forall_le_add (fun y hy ↦ ⟨(hw y hy).1, (hw y hy).2⟩) continuous hz le
  have interior : K ∈ 𝓝 y := mem_interior_iff_mem_nhds.1
    ((mem_interior_iff_notMem_frontier hy).2 fun mem ↦ (lt y mem).not_ge le)
  simp only [φ, add_right_comm _ _ a] at above eq
  exact (hw y hy).ne_of_eventually_le ((hh y hy).add (harmonicAt_const a)) neg
    (eventually_of_mem interior above) eq

theorem le_of_le_on_frontier {w : ℂ → EReal} {h : ℂ → ℝ} {K : Set ℂ} {z : ℂ}
    (hw : PlurisubharmonicOn w K) (hK : IsCompact K) (hh : HarmonicOnNhd h K)
    (le : ∀ y ∈ frontier K, w y ≤ h y) (hz : z ∈ K) : w z ≤ h z :=
  EReal.le_coe_of_forall_pos_le_add_mul 1 fun ε hε ↦ le_of_lt <|
    hw.lt_of_lt_on_frontier hK (hh.add (harmonicOnNhd_const (ε * 1)))
      (fun y hy ↦ (le y hy).trans_lt (EReal.coe_lt_coe (by simpa))) hz

theorem le_re_of_le_re_sphere {w : ℂ → EReal} {r : ℝ} (hw : PlurisubharmonicOn w (closedBall 0 r))
    (hr : 0 ≤ r) {h : ℂ → ℂ} (hh : Differentiable ℂ h) (hle : ∀ t ∈ sphere 0 r, w t ≤ (h t).re) :
    w 0 ≤ (h 0).re :=
  hw.le_of_le_on_frontier (isCompact_closedBall ..) (fun t _ ↦ (hh.analyticAt t).harmonicAt_re)
    (fun t ht ↦ hle t (frontier_closedBall_subset_sphere ht)) (mem_closedBall_self hr)

open Real in
theorem le_of_le_on_frontier_of_finite {u : ℂ → EReal} {K Z : Set ℂ} {B M : ℝ} {z : ℂ}
    (hu : PlurisubharmonicOn u (K \ Z)) (hK : IsCompact K) (hZ : Z.Finite)
    (bounded : ∀ t ∈ K \ Z, u t ≤ B) (le : ∀ t ∈ frontier K, u t ≤ M) (hz : z ∈ K \ Z) :
    u z ≤ M := by
  let f (t) := ∏ a ∈ hZ.toFinset, (t - a)
  have hf : Differentiable ℂ f := by fun_prop
  have ne_iff {t} : f t ≠ 0 ↔ t ∉ Z := by simp [f, Finset.prod_eq_zero_iff, sub_eq_zero]
  obtain ⟨A, f_le⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine EReal.le_coe_of_forall_pos_le_add_mul (A - log ‖f z‖) fun ε hε ↦ ?_
  let c := min ‖f z‖ (exp (A - (B - M) / ε))
  have hc : 0 < c := lt_min (norm_pos_iff.2 (ne_iff.2 hz.2)) (exp_pos _)
  let K' := K ∩ {t | c ≤ ‖f t‖}
  have compact : IsCompact K' := hK.inter_right (isClosed_le continuous_const hf.continuous.norm)
  have ne {t} (ht : t ∈ K') : f t ≠ 0 := norm_pos_iff.1 (hc.trans_le ht.2)
  have subset : K' ⊆ K \ Z := fun t ht ↦ ⟨ht.1, ne_iff.1 (ne ht)⟩
  have harmonic : HarmonicOnNhd (fun t ↦ M + ε * (A - log ‖f t‖)) K' := fun t ht ↦
    (harmonicAt_const M).add
      ((harmonicAt_const A).sub ((hf.analyticAt t).harmonicAt_log_norm (ne ht))).const_smul
  have boundary (t) (ht : t ∈ frontier K') : u t ≤ (M + ε * (A - log ‖f t‖) : ℝ) := by
    have mem := compact.isClosed.frontier_subset ht
    obtain ⟨edge, -⟩ | ⟨-, level⟩ := frontier_inter_subset _ _ ht
    · grw [le t edge, log_le_self (norm_nonneg _), f_le t mem.1, sub_self, mul_zero, add_zero]
    · have eq : c = ‖f t‖ := frontier_le_subset_eq continuous_const hf.continuous.norm level
      have log_le : log c ≤ A - (B - M) / ε := (log_le_iff_le_exp hc).2 (min_le_right ..)
      grw [bounded t (subset mem), ← eq, log_le, sub_sub_cancel, mul_div_cancel₀ _ hε.ne',
        add_sub_cancel]
  exact (hu.mono subset).le_of_le_on_frontier compact harmonic boundary ⟨hz.1, min_le_left ‖f z‖ _⟩

theorem lt_of_lt_on_sphere (hw : PlurisubharmonicOn w U) {γ : ℂ → E} {h : ℂ → ℝ} {r : ℝ}
    (hγ : AnalyticOnNhd ℂ γ (closedBall 0 r)) (mem : ∀ t ∈ closedBall 0 r, γ t ∈ U)
    (hh : HarmonicOnNhd h (closedBall 0 r)) (lt : ∀ t ∈ sphere 0 r, w (γ t) < h t) {t}
    (ht : t ∈ closedBall 0 r) : w (γ t) < h t :=
  lt_of_lt_on_frontier (w := w ∘ γ) (fun t ht ↦ (hw _ (mem t ht)).comp (hγ t ht))
    (isCompact_closedBall ..) hh (fun t ht ↦ lt t (frontier_closedBall_subset_sphere ht)) ht

end PlurisubharmonicOn

theorem plurisubharmonicAt_of_disc_comparison [CompleteSpace E] (usc : UpperSemicontinuousAt w z)
    (ne_top : w z ≠ ⊤) (hU : U ∈ 𝓝 z) (compare : ∀ r > 0, ∀ (γ : ℂ → E) (h : ℂ → ℝ),
      AnalyticOnNhd ℂ γ (closedBall 0 r) → (∀ t ∈ closedBall 0 r, γ t ∈ U) →
      HarmonicOnNhd h (closedBall 0 r) → (∀ t ∈ sphere 0 r, w (γ t) < h t) → w (γ 0) < h 0) :
    PlurisubharmonicAt w z := by
  refine ⟨usc, ne_top, ?_⟩
  rintro γ hγ rfl h hh b neg le
  obtain ⟨r, hr, disc⟩ := nhds_basis_closedBall.eventually_iff.1
    (hγ.eventually_analyticAt.and (hh.eventually.and (le.and (hγ.continuousAt hU))))
  choose analytic harmonic le mem using disc
  refine (compare r hr γ h analytic mem harmonic fun t ht ↦ (le ht.le).trans_lt ?_).ne
  rw [mem_sphere_zero_iff_norm.1 ht]
  exact EReal.coe_lt_coe (add_lt_of_neg_right _ (mul_neg_of_neg_of_pos neg (by positivity)))

end SeveralVariables
