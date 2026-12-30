import Gln.GaussianModel.FiniteCovers.Algebraicity.Sections.HorizontalLayer
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.Surface
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags Real NeutralBundleDegrees Filter Topology MeasureTheory Sec
open scoped ENNReal
variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} [Group G] [Fintype G] {K : Cells 𝒟 G} [inst : Terms W K] {Q : Surface K}
  {S : Finset ℕ} {p p' : ℕ} {c s t a a' b : ℝ} {B : Strip G} {C C' : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {X Y : W.Sub Unit}
  {ω : W.Place} {φ : Equiv.Perm G}

theorem len_lam (k : IsMarking K.Split C) (B : Strip G) : GaussianFoundations.Flag.mean (lam C B) = 1 + GaussianFoundations.Flag.mean (av C) := by
  rw [lam, GaussianFoundations.Flag.mean_shift, rate_one, len_translateAverage k (exp_pos _), mean_av k]; ring

theorem Small.lam_nonneg (k : Q.Small S C) (B : Strip G) (R : Reduced W) : 0 ≤ GaussianFoundations.Flag.map (lam C B) R.red := by
  rw [← GaussianFoundations.Flag.map_zero R.red]
  exact GaussianFoundations.Flag.map_mono _ ((anchor_nonneg (by norm_num)).trans (k.inCap_lam B).1)

private def fail (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (ω : W.Place) (φ : Equiv.Perm G) (P ξ : ℝ) (σ : G) : ℝ :=
  GaussianFoundations.Flag.excess (GaussianFoundations.Flag.map (translateAverage C (exp ξ) σ) (fibreAt ω).red) (GaussianFoundations.Flag.map (translateAverage C (exp (ξ + P)) (φ σ)) (fibreAt ω).red) 0

private theorem sum_fail_le (f : Q.Frame S p p' c) (k : Q.Small S C) (w : Q.IsPlace p ω φ) {N M : ℕ} {h δ : ℝ} (d : 0 < δ)
    (t : ∀ ξ (i : ℕ × G), Thin (per ξ (log p) N h i) ∧ Q.slack c (per ξ (log p) N h i) ≤ δ * δ) (e : M * (h * log p) = 1) (ξ : ℝ) :
    ∑ i ∈ Finset.range N ×ˢ .univ, fail C ω φ (log p) (ξ + i.1 * (log p / N)) i.2 ≤ N * Fintype.card G * (3 * δ + h * log p) := by
  have th (i) := (t ξ i).1
  have n0 := per_ne th
  set α := h * log p with hα
  have a0 : 0 < α := mul_pos (th (0, 1)).pos (log_pos f.fst)
  let B : ℕ × G → Strip G := per ξ (log p) N h
  let B' (i : ℕ × G) : Strip G := per (ξ + log p) (log p) N h (i.1, φ i.2)
  let μ (i) := GaussianFoundations.Flag.map (lam C (B i)) (fibreAt ω).red ⊓ GaussianFoundations.Flag.map (lam C (B' i)) (fibreAt ω).red
  have g := (fibreAt ω).grade_red
  have mass (ξ) (i : ℕ × G) : (per ξ (log p) N h i).mass = (N * Fintype.card G : ℝ)⁻¹ * α := by rw [per_mass, hα]; ring
  have layer (j) (m : j ∈ Finset.range M) :
      GaussianFoundations.rk (Q.sections S C ⊓ Q.horizontalVanishing p (j * α)) - GaussianFoundations.rk (Q.sections S C ⊓ Q.horizontalVanishing p ((j + 1 : ℕ) * α)) ≤
        ∑ i ∈ Finset.range N ×ˢ .univ, (N * Fintype.card G : ℝ)⁻¹ * (α * (2 * δ) + α * GaussianFoundations.rk ((μ i) (j * α - δ))) := by
    have b1 : j * α + α ≤ 1 := by nlinarith [show (j + 1 : ℝ) ≤ M from mod_cast Finset.mem_range.1 m]
    have j0 : 0 ≤ j * α := by positivity
    have fl (ξ) := fills_ord w (fun i => (t ξ i).1) j0 rfl b1 .univ
    have n := ht_inf_zero k.ht_sections (eht_horizontalVanishing f.fst (j * α))
    have near (ξ i) (m : i ∈ Finset.range N ×ˢ .univ) := (excess_red_cylinder_le (R := fibreAt ω) (t ξ i).1 ((fl ξ).gap_ker i m)
      (inf_le_right (a := Q.sections S C)) ((lam C (per ξ (log p) N h i)) (j * α - δ))).trans
      (c := (per ξ (log p) N h i).mass * δ) <| le_of_mul_le_mul_left (by
        have := f.mul_gap_le k (t ξ i).1 (d := 0) (a' := 0) (a := j * α) (j * α - δ) (ht_ne_of_zero n)
          (by rw [horizontalVanishing_of_nonpos f.snd le_rfl, inf_top_eq]) (by simpa using Lies.zero ..)
        rw [n, ENNReal.toReal_zero, zero_div] at this
        linarith [mul_le_mul_of_nonneg_left (t ξ i).2 (t ξ i).1.mass_pos.le]) d
    have := (fl ξ).gap_le (inf_le_right (a := Q.sections S C)) fun i => (μ i) (j * α - δ)
    rw [gap_red _ n (eht_horizontalVanishing f.fst _), gap_ord_ord f.fst j0 (by linarith) b1, sum_per_univ th, GaussianFoundations.excess_eq_rank_sub_rank_inf₂ (_ ⊓ _), inf_assoc,
      inf_eq_right.2 (antitone_horizontalVanishing (by linarith)), add_sub_cancel_left, sub_self, zero_add] at this
    rw [Nat.cast_succ, add_one_mul]
    refine this.trans (Finset.sum_le_sum fun i m => ?_)
    have x := near ξ i m
    have y := near (ξ + log p) (i.1, φ i.2) (by simpa using m)
    have cr : (fibreAt ω).red (Q.ker (B' i) ⊓ (Q.ord p) (j * α)) = _ :=
      Eq.trans (by simp only [B', per, add_right_comm _ (log p)]) (w.cross (th i).toOk j0 b1)
    rw [stripValuePreimage, (red_left_le cr.le).antisymm (red_left_le cr.ge), ← stripValuePreimage] at y
    rw [mass] at x y ⊢
    conv_lhs => arg 1; simp only [μ, GaussianFoundations.Flag.inf_apply, map_apply_of_isSpec g, stripValuePreimage_inf]
    linarith [(GaussianFoundations.excess_inf_le₂ ..).trans (add_le_add x y)]
  have total := Finset.sum_le_sum layer
  rw [Finset.sum_range_sub' fun j : ℕ => GaussianFoundations.rk (Q.sections S C ⊓ Q.horizontalVanishing p (j * α)), e, horizontalVanishing_of_one_le f.fst le_rfl,
    horizontalVanishing_of_nonpos f.fst (by simp), inf_top_eq, inf_bot_eq, GaussianFoundations.rk_bot, sub_zero, Finset.sum_comm] at total
  have := k.le_len_sections.trans (total.trans (Finset.sum_le_sum (g := fun i => (N * Fintype.card G : ℝ)⁻¹ *
    (1 + GaussianFoundations.Flag.mean (av C) + (3 * δ + α) - fail C ω φ (log p) (ξ + i.1 * (log p / N)) i.2)) fun i _ => by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc (M : ℝ), e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have l := gap_eq (GaussianFoundations.Flag.map (lam C (B i)) (fibreAt ω).red) (GaussianFoundations.Flag.map (lam C (B' i)) (fibreAt ω).red)
      rw [mean_map_of_isSpec g, len_lam k.isMarking] at l
      conv_lhs at l => simp only [lam, map_shift_of_isSpec g, gap_shift, B, B', per_lo, per_σ, add_right_comm ξ (log p)]
      rw [fail, l]
      linarith [sum_len_step_le (y := μ i) (by simpa using g.rk_top) (le_inf (k.lam_nonneg _ _) (k.lam_nonneg _ _)) a0.le d.le M]))
  rw [← Finset.mul_sum, le_inv_mul_iff₀ (by positivity), Finset.sum_sub_distrib] at this
  simp only [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul] at this
  linarith

private theorem fail_le (f : Q.Frame S p p' c) (k : Q.Small S C) (w : Q.IsPlace p ω φ) (ξ : ℝ) (σ : G) :
    fail C ω φ (log p) ξ σ ≤ 0 := by
  by_contra! pos
  have P := log_pos f.fst
  have ct (σ) := (continuous_map_of_isSpec (fibreAt ω).grade_red).comp (continuous_translateAverage k.isMarking σ)
  have : Continuous (fail C ω φ (log p) · σ) := (ct σ).gap ((ct _).comp (continuous_add_const _))
  obtain ⟨r, r0, near⟩ := Metric.eventually_nhds_iff.1 ((this.tendsto ξ).eventually_const_le (half_lt_self pos))
  generalize fail C ω φ (log p) ξ σ = g at pos near
  obtain ⟨N₁, n₁, lt⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (log p)).eventually_lt_const r0)).exists
  obtain ⟨δ, d, e⟩ : ∃ δ > 0, N₁ * Fintype.card G * 10 * δ = g := ⟨_, by positivity, mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨N₂, n₂, -, ev⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop' n₁).eventually
    (Q.eventually_per c P (mul_pos d d)))).exists
  have inv := tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const P)
  obtain ⟨M, m, big, -, t⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_div_atTop_nhds_zero_nat 1).eventually_le_const d).and
    (inv.eventually ev))).exists
  have up := sum_fail_le (M := M) f k w d t (by simp only [Function.comp]; field_simp) ξ
  rw [show ((fun x : ℝ => x⁻¹) ∘ fun x : ℕ => x * log p) M * log p = 1 / M by simp only [Function.comp]; field_simp] at up
  have low := (Finset.card_nsmul_le_sum (Finset.range N₂ ×ˢ {σ}) _ (g / 2) fun i m => by
    obtain ⟨a, b⟩ := Finset.mem_product.1 m
    rw [Finset.mem_singleton.1 b]
    refine near (lt_of_le_of_lt ?_ lt)
    rw [dist_self_add_left, norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.mem_range.1 a).le) (by positivity)).trans_eq
      (by simp only [id, Nat.cast_mul]; field_simp)).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.product_subset_product (Finset.range_mono (Nat.le_mul_of_pos_left _ n₁)) (Finset.subset_univ _))
    fun _ _ _ => GaussianFoundations.Flag.excess_nonneg ..).trans up)
  simp only [Finset.card_product, Finset.card_range, Finset.card_singleton, mul_one, nsmul_eq_mul, id, Nat.cast_mul, ← e] at low
  have : (0 : ℝ) < N₁ * N₂ * Fintype.card G := by positivity
  linarith [mul_pos this d, mul_le_mul_of_nonneg_left big this.le]

theorem tendsto_translateAverage_clip (k : MarkedAt K.Split Q.Good S C) (hs : 0 < s) (σ : G) :
    Tendsto (fun R : ℝ => translateAverage (fun v => clip (C v) (-R) R) s σ) atTop (𝓝 (translateAverage C s σ)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ((eventually_ge_atTop 0).mono
    fun R r => (dist_translateAverage_le (k.clip r).isMarking k.isMarking hs σ).trans_eq (mass_eq_sum ((k.clip r).map₂ k dist).zero)) ?_)
  simpa using tendsto_finsetSum S fun q _ => (tendsto_finsetSum .univ fun γ _ =>
    tendsto_iff_dist_tendsto_zero.1 (tendsto_truncation (C (q, γ)))).div_const (Nat.card G : ℝ)

theorem cross (σ : G) (g : Q.Good p) (w : Q.IsPlace p ω φ) (k : MarkedAt K.Split Q.Good S C) (n : ∀ v, Neutral (C v)) (out : p ∉ S)
    (hs : 0 < s) : GaussianFoundations.Flag.map (translateAverage C (p * s) (φ σ)) (fibreAt ω).red = GaussianFoundations.Flag.map (translateAverage C s σ) (fibreAt ω).red := by
  obtain ⟨p', c, f⟩ := exists_frame_of k.good g out
  have p0 : (0 : ℝ) < p := mod_cast (Q.prime g).pos
  have gr := (fibreAt ω).grade_red
  have t {s} (hs : 0 < s) (σ) := ((continuous_map_of_isSpec gr).tendsto _).comp (tendsto_translateAverage_clip k hs σ)
  refine tendsto_nhds_unique_of_eventuallyEq (t (mul_pos p0 hs) _) (t hs _) ((eventually_ge_atTop 0).mono fun R r => ?_)
  obtain ⟨β, b, le⟩ := exists_pos_mul_lt (a := (1 / 4 : ℝ)) (by norm_num) (S.card * (2 * R))
  have := le_of_gap (fail_le f (small_squash k n r b.le (by linarith)) w (log (s / β)) σ)
  rw [translateAverage_squash k r b (exp_pos _), translateAverage_squash k r b (exp_pos _), exp_add, exp_log (div_pos hs b), exp_log p0, mul_right_comm,
    div_mul_cancel₀ _ b.ne', mul_comm s] at this
  have := dil_mono β⁻¹ this
  simp only [map_smul_of_isSpec gr, inv_dil_dil b, map_shift_of_isSpec gr, shift_le_shift_iff] at this
  exact (GaussianFoundations.Flag.eq_of_le_of_mean_le this (by simp only [mean_map_of_isSpec gr, len_translateAverage (k.clip r).isMarking, hs, mul_pos p0 hs, le_rfl])).symm

theorem displ_translateAverage (σ : G) (k : MarkedAt K.Split Q.Good S C) (n : ∀ v, Neutral (C v)) (hs : 0 < s) :
    (translateAverage C s σ).law = (av C).law := by
  refine (differenceLaw_zero_left _).symm.trans (.trans (differenceLaw_eq_of_call fun t => ?_) (differenceLaw_zero_left _))
  have e (ω) (y : GaussianFoundations.Flag (W.Sub Unit)) : surplus (GaussianFoundations.Flag.map y (fibreAt ω).red) t = surplus y t := by
    simp only [surplus_eq, gap_eq_integral, GaussianFoundations.Flag.const_apply, map_apply_of_isSpec (fibreAt ω).grade_red]
    exact congrArg _ (funext fun u => by split_ifs <;> simp [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, gap_eq, len_grade (fibreAt ω).grade_red])
  simpa [exp_log hs, surplus] using Q.generate S (f := fun ξ σ => surplus (translateAverage C (exp ξ) σ) t)
    (fun σ => continuous_const.call (continuous_translateAverage k.isMarking σ) continuous_const) (fun p ω φ g out w ξ σ => by
      rw [← e ω, exp_add, exp_log (mod_cast (Q.prime g).pos), mul_comm, cross σ g w k n out (exp_pos ξ), e]) (log s) σ

theorem norm_translateAverage (σ : G) (k : MarkedAt K.Split Q.Good S C) (n : ∀ v, Neutral (C v)) (hs : 0 < s) :
    ‖translateAverage C s σ‖ = ‖av C‖ := (sq_eq_sq₀ (GaussianFoundations.Flag.norm_nonneg _) (GaussianFoundations.Flag.norm_nonneg _)).1 <| by
  rw [GaussianFoundations.Flag.norm_sq, GaussianFoundations.Flag.norm_sq, displ_translateAverage σ k n hs]

theorem Small.len_step (k : Q.Small S C) (B : Strip G) (t : ℝ) : GaussianFoundations.rk ((lam C B) t) = rho C t := by
  rw [lam, GaussianFoundations.Flag.shift_apply]
  exact (GaussianFoundations.Flag.law_Ici _ _).symm.trans (displ_translateAverage B.σ k.toMarkedAt k.neutral (exp_pos B.lo) ▸ GaussianFoundations.Flag.law_Ici (av C) _)

end FiniteCoverTheory.DivisibilityMarkings.Av.Surface
