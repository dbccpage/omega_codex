import Mathlib

open Filter Topology Set
open scoped ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.Means

def LogInvSubOne (σ : ℝ) : ℝ := Real.log (σ - 1)⁻¹

theorem tendsto_neg_log_sub_one_atTop : Tendsto LogInvSubOne (𝓝[>] 1) atTop := by
  have a : Tendsto (fun σ : ℝ => σ - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun σ : ℝ => σ - 1) (𝓝 1) (𝓝 (1 - 1)) := (continuous_id.sub continuous_const).tendsto 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_pos.2 (mem_Ioi.1 hx)
  exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp a)

theorem hasDerivAt_neg_log_sub_one {σ : ℝ} (h : 1 < σ) : HasDerivAt LogInvSubOne (-(σ - 1)⁻¹) σ := by
  have e : LogInvSubOne = fun x => -Real.log (x - 1) := funext fun x => Real.log_inv _
  have d := (((hasDerivAt_id' σ).sub_const 1).log (sub_pos.2 h).ne').fun_neg
  rw [e]
  rwa [one_div] at d

theorem lhopital_div_log_tendsto_zero {F G : ℝ → ℂ} (hF : ∀ σ > 1, HasDerivAt F (G σ) σ) (h : Tendsto (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ) * G σ) (𝓝[>] 1) (𝓝 0)) :
    Tendsto (fun σ => F σ / (LogInvSubOne σ : ℂ)) (𝓝[>] 1) (𝓝 0) := by
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε e0 => ?_
  have h1 := NormedAddGroup.tendsto_nhds_zero.1 h (ε / 2) (half_pos e0)
  obtain ⟨b, hb, H⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h1
  have b1 : 1 < b := hb
  have key : ∀ σ ∈ Ioc 1 b, ‖F b - F σ‖ ≤ ε / 2 * (LogInvSubOne σ - LogInvSubOne b) := fun σ hσ => by
    have g : ∀ x, σ ≤ x → 1 < x := fun x hx => hσ.1.trans_le hx
    have dB : ∀ x, σ ≤ x → HasDerivAt (fun x => ε / 2 * (LogInvSubOne σ - LogInvSubOne x)) (ε / 2 * (x - 1)⁻¹) x := fun x hx => by
      exact (((hasDerivAt_neg_log_sub_one (g x hx)).const_sub (LogInvSubOne σ)).const_mul (ε / 2)).congr_deriv (by rw [neg_neg])
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun x => F x - F σ) (f' := G) (a := σ) (b := b)
      (B := fun x => ε / 2 * (LogInvSubOne σ - LogInvSubOne x)) (B' := fun x => ε / 2 * (x - 1)⁻¹)
      (fun x hx => ((hF x (g x hx.1)).sub_const _).continuousAt.continuousWithinAt)
      (fun x hx => ((hF x (g x hx.1)).sub_const _).hasDerivWithinAt) (by simp)
      (fun x hx => (dB x hx.1).continuousAt.continuousWithinAt) (fun x hx => (dB x hx.1).hasDerivWithinAt) (fun x hx => ?_) ⟨hσ.2, le_rfl⟩
    have p := sub_pos.2 (g x hx.1)
    have l : ‖((x - 1 : ℝ) : ℂ) * G x‖ < ε / 2 := H ⟨g x hx.1, hx.2.le⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg p.le] at l
    rw [← div_eq_mul_inv, le_div_iff₀ p]
    linarith
  filter_upwards [Ioc_mem_nhdsGT b1, tendsto_neg_log_sub_one_atTop.eventually_gt_atTop 0, tendsto_neg_log_sub_one_atTop.eventually_gt_atTop ((‖F b‖ - ε / 2 * LogInvSubOne b) / (ε / 2))] with σ h1 h2 h3
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h2.le, div_lt_iff₀ h2]
  rw [div_lt_iff₀ (half_pos e0)] at h3
  have k := key σ h1
  have n := norm_sub_norm_le (F σ) (F b)
  rw [norm_sub_rev] at n
  linarith

theorem lhopital_div_log_tendsto {F G : ℝ → ℂ} {c : ℂ} (hF : ∀ σ > 1, HasDerivAt F (-G σ) σ) (h : Tendsto (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ) * G σ) (𝓝[>] 1) (𝓝 c)) :
    Tendsto (fun σ => F σ / (LogInvSubOne σ : ℂ)) (𝓝[>] 1) (𝓝 c) := by
  have a := lhopital_div_log_tendsto_zero (F := fun σ => F σ - c * (LogInvSubOne σ : ℂ)) (G := fun σ => -G σ - c * ((-(σ - 1)⁻¹ : ℝ) : ℂ))
    (fun σ hσ => (hF σ hσ).fun_sub ((hasDerivAt_neg_log_sub_one hσ).ofReal_comp.const_mul c)) (by
      have t := h.neg.add_const c
      rw [neg_add_cancel] at t
      refine t.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      have : ((σ - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_pos.2 (mem_Ioi.1 hσ)).ne'
      rw [Complex.ofReal_neg, Complex.ofReal_inv]
      field_simp
      ring)
  have t := a.add_const c
  rw [zero_add] at t
  refine t.congr' ?_
  filter_upwards [tendsto_neg_log_sub_one_atTop.eventually_gt_atTop 0] with σ hσ
  have : (LogInvSubOne σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ.ne'
  field_simp
  ring

variable {ι : Type} {q : ι → ℝ}

def D (q : ι → ℝ) (φ : ι → ℂ) (σ : ℝ) : ℂ := ∑' v, φ v * (q v ^ (-σ) : ℝ)
def A (q : ι → ℝ) (φ : ι → ℂ) (σ : ℝ) : ℂ := D q φ σ / (LogInvSubOne σ : ℂ)
def Bd (φ : ι → ℂ) : Prop := ∃ C, ∀ v, ‖φ v‖ ≤ C

theorem fin (hq : ∀ v, 2 ≤ q v) {φ : ι → ℂ} (h : ∀ᶠ v in cofinite, φ v = 0) : Tendsto (A q φ) (𝓝[>] 1) (𝓝 0) := by
  have s : Summable fun v => ‖φ v‖ := summable_of_hasFiniteSupport (h.subset fun v hv c => hv (norm_eq_zero.2 c))
  have t := tendsto_neg_log_sub_one_atTop.const_div_atTop (∑' v, ‖φ v‖)
  refine squeeze_zero_norm' ?_ t
  filter_upwards [self_mem_nhdsWithin, tendsto_neg_log_sub_one_atTop.eventually_gt_atTop 0] with σ h1 h2
  have h1' : 1 < σ := h1
  rw [A, norm_div, Complex.norm_real, Real.norm_of_nonneg h2.le]
  refine div_le_div_of_nonneg_right (tsum_of_norm_bounded s.hasSum fun v => ?_) h2.le
  have p := hq v
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))

section
variable (hq : ∀ v, 2 ≤ q v) (hs : ∀ σ > (1 : ℝ), Summable fun v => Real.log (q v) * q v ^ (-σ))
include hq hs

theorem summable_norm_rpow_neg₂ {σ : ℝ} (h : 1 < σ) : Summable fun v => q v ^ (-σ) := by
  refine .of_nonneg_of_le (fun v => Real.rpow_nonneg (by linarith [hq v]) _) (fun v => ?_) ((hs σ h).mul_left 2)
  have p : 0 ≤ q v ^ (-σ) := Real.rpow_nonneg (by linarith [hq v]) _
  have l := Real.log_le_log two_pos (hq v)
  have := Real.log_two_gt_d9
  nlinarith

omit hs in
theorem term_le {φ : ι → ℂ} {C : ℝ} (b : ∀ v, ‖φ v‖ ≤ C) (σ : ℝ) (v : ι) : ‖φ v * (q v ^ (-σ) : ℝ)‖ ≤ C * q v ^ (-σ) := by
  have p : 0 ≤ q v ^ (-σ) := Real.rpow_nonneg (by linarith [hq v]) _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg p]
  exact mul_le_mul_of_nonneg_right (b v) p

theorem summable_bounded_mul_rpow_neg {φ : ι → ℂ} (b : Bd φ) {σ : ℝ} (h : 1 < σ) : Summable fun v => φ v * (q v ^ (-σ) : ℝ) := by
  obtain ⟨C, hC⟩ := b
  exact .of_norm_bounded ((summable_norm_rpow_neg₂ hq hs h).mul_left C) (term_le hq hC σ)

theorem deriv {φ : ι → ℂ} (b : Bd φ) {σ : ℝ} (h : 1 < σ) : HasDerivAt (D q φ) (-∑' v, φ v * (Real.log (q v) * q v ^ (-σ) : ℝ)) σ := by
  obtain ⟨τ, t1, t2⟩ := exists_between h
  have s0 := summable_bounded_mul_rpow_neg hq hs b h
  obtain ⟨C, hC⟩ := b
  rw [← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun v σ => φ v * (q v ^ (-σ) : ℝ)) (g' := fun v σ => -(φ v * (Real.log (q v) * q v ^ (-σ) : ℝ)))
    ((hs τ t1).mul_left C) isOpen_Ioi (isPreconnected_Ioi (a := τ)) (fun v y _ => ?_) (fun v y hy => ?_) t2 s0 t2
  · have d := ((((hasDerivAt_id' y).fun_neg).const_rpow (a := q v) (by linarith [hq v])).ofReal_comp).const_mul (φ v)
    refine d.congr_deriv ?_
    rw [mul_neg, mul_one, neg_mul, Complex.ofReal_neg, mul_neg]
  · have p := hq v
    have l0 : 0 ≤ Real.log (q v) := Real.log_nonneg (by linarith)
    have y1 : τ < y := hy
    have r : q v ^ (-y) ≤ q v ^ (-τ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have n : 0 ≤ Real.log (q v) * q v ^ (-y) := mul_nonneg l0 (Real.rpow_nonneg (by linarith) _)
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg n]
    exact mul_le_mul (hC v) (mul_le_mul_of_nonneg_left r l0) n ((norm_nonneg _).trans (hC v))

theorem abel {φ : ι → ℂ} (b : Bd φ) {c : ℂ}
    (h : Tendsto (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ) * ∑' v, φ v * (Real.log (q v) * q v ^ (-σ) : ℝ)) (𝓝[>] 1) (𝓝 c)) : Tendsto (A q φ) (𝓝[>] 1) (𝓝 c) :=
  lhopital_div_log_tendsto (fun _ hσ => deriv hq hs b hσ) h

theorem A_add {φ ψ : ι → ℂ} (a : Bd φ) (b : Bd ψ) : ∀ᶠ σ in 𝓝[>] 1, A q φ σ + A q ψ σ = A q (φ + ψ) σ := by
  filter_upwards [self_mem_nhdsWithin] with σ h
  simp only [A, D, Pi.add_apply, add_mul]
  rw [(summable_bounded_mul_rpow_neg hq hs a h).tsum_add (summable_bounded_mul_rpow_neg hq hs b h), add_div]

omit hq hs in
theorem A_mul (c : ℂ) (φ : ι → ℂ) (σ : ℝ) : A q (fun v => c * φ v) σ = c * A q φ σ := by
  simp only [A, D, mul_assoc, tsum_mul_left, mul_div_assoc]

omit hq hs in
theorem A_conj (φ : ι → ℂ) (σ : ℝ) : A q (fun v => conj (φ v)) σ = conj (A q φ σ) := by
  simp only [A, D, map_div₀, Complex.conj_tsum, map_mul, Complex.conj_ofReal]

omit hq hs in
theorem A_re (φ : ι → ℂ) (σ : ℝ) : (A q φ σ).re = (D q φ σ).re / LogInvSubOne σ := Complex.div_ofReal_re _ _

theorem A_le {φ ψ : ι → ℂ} (a : Bd φ) (b : Bd ψ) (l : ∀ v, (φ v).re ≤ (ψ v).re) : ∀ᶠ σ in 𝓝[>] 1, (A q φ σ).re ≤ (A q ψ σ).re := by
  filter_upwards [self_mem_nhdsWithin, tendsto_neg_log_sub_one_atTop.eventually_gt_atTop 0] with σ h h2
  rw [A_re, A_re]
  refine div_le_div_of_nonneg_right ?_ h2.le
  refine hasSum_le (fun v => ?_) (Complex.hasSum_re (summable_bounded_mul_rpow_neg hq hs a h).hasSum) (Complex.hasSum_re (summable_bounded_mul_rpow_neg hq hs b h).hasSum)
  rw [Complex.re_mul_ofReal, Complex.re_mul_ofReal]
  exact mul_le_mul_of_nonneg_right (l v) (Real.rpow_nonneg (by linarith [hq v]) _)

theorem A_norm {φ : ι → ℂ} {C : ℝ} (b : ∀ v, ‖φ v‖ ≤ C) : ∀ᶠ σ in 𝓝[>] 1, ‖A q φ σ‖ ≤ |C| * ‖A q 1 σ‖ := by
  filter_upwards [self_mem_nhdsWithin] with σ h
  rw [A, A, norm_div, norm_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have e : D q 1 σ = ((∑' v, q v ^ (-σ) : ℝ) : ℂ) := by simp only [D, Pi.one_apply, one_mul, Complex.ofReal_tsum]
  refine (tsum_of_norm_bounded ((summable_norm_rpow_neg₂ hq hs h).hasSum.mul_left C) (term_le hq b σ)).trans ?_
  rw [e, Complex.norm_real, Real.norm_eq_abs, ← abs_mul]
  exact le_abs_self _

omit hq hs in
theorem bd_fin {φ : ι → ℂ} (h : ∀ᶠ v in cofinite, φ v = 0) : Bd φ := by
  have s : Summable fun v => ‖φ v‖ := summable_of_hasFiniteSupport (h.subset fun v hv c => hv (norm_eq_zero.2 c))
  exact ⟨_, fun v => s.le_tsum v fun _ _ => norm_nonneg _⟩

theorem A_ae {φ ψ : ι → ℂ} (a : Bd φ) (e : φ =ᶠ[cofinite] ψ) : Tendsto (fun σ => A q ψ σ - A q φ σ) (𝓝[>] 1) (𝓝 0) := by
  have z : ∀ᶠ v in cofinite, (ψ - φ) v = 0 := e.mono fun v hv => sub_eq_zero.2 hv.symm
  refine (fin hq z).congr' ?_
  filter_upwards [A_add hq hs a (bd_fin z)] with σ h
  rw [add_sub_cancel] at h
  rw [← h, add_sub_cancel_left]

def HasPositiveUpperMean (q : ι → ℝ) (φ : ι → ℂ) : Prop := ∃ δ > (0 : ℝ), ∃ᶠ σ : ℝ in 𝓝[>] 1, δ * LogInvSubOne σ ≤ (D q φ σ).re

omit hq hs in
theorem hasPositiveUpperMean_iff_frequently {φ : ι → ℂ} : HasPositiveUpperMean q φ ↔ ∃ δ > (0 : ℝ), ∃ᶠ σ : ℝ in 𝓝[>] 1, δ ≤ (A q φ σ).re :=
  exists_congr fun _ => and_congr_right fun _ => frequently_congr <| (tendsto_neg_log_sub_one_atTop.eventually_gt_atTop 0).mono fun σ h => by rw [A_re, le_div_iff₀ h]

theorem corr {φ ψ : ι → ℂ} (a : Bd φ) (e : φ =ᶠ[cofinite] ψ) (h : HasPositiveUpperMean q φ) : HasPositiveUpperMean q ψ := by
  obtain ⟨δ, d0, h⟩ := hasPositiveUpperMean_iff_frequently.1 h
  refine hasPositiveUpperMean_iff_frequently.2 ⟨δ / 2, half_pos d0, (h.and_eventually (NormedAddGroup.tendsto_nhds_zero.1 (A_ae hq hs a e) _ (half_pos d0))).mono fun σ hσ => ?_⟩
  have l := (abs_le.1 ((Complex.abs_re_le_norm _).trans hσ.2.le)).1
  rw [Complex.sub_re] at l
  linarith [hσ.1]

structure IsGeneralisedDirichletMean (q : ι → ℝ) (M : (ι → ℂ) → ℂ) : Prop where
  lim : ∀ φ c, Bd φ → Tendsto (A q φ) (𝓝[>] 1) (𝓝 c) → M φ = c
  add : ∀ φ ψ, Bd φ → Bd ψ → M (φ + ψ) = M φ + M ψ
  mul : ∀ (c : ℂ) φ, Bd φ → M (fun v => c * φ v) = c * M φ
  star : ∀ φ, Bd φ → M (fun v => conj (φ v)) = conj (M φ)
  ae : ∀ φ ψ, Bd φ → φ =ᶠ[cofinite] ψ → M φ = M ψ
  le : ∀ φ ψ, Bd φ → Bd ψ → (∀ᶠ v in cofinite, (φ v).re ≤ (ψ v).re) → (M φ).re ≤ (M ψ).re
  corr : ∀ φ, Bd φ → 0 < (M φ).re → HasPositiveUpperMean q φ

theorem exists_bound_of_tendsto_nhdsGT_one {c₁ : ℂ} (h1 : Tendsto (A q 1) (𝓝[>] 1) (𝓝 c₁)) : ∃ M, IsGeneralisedDirichletMean q M := by
  classical
  let U : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] 1)
  have hU : (U : Filter ℝ) ≤ 𝓝[>] 1 := Ultrafilter.of_le _
  let M : (ι → ℂ) → ℂ := fun φ => limUnder U (A q φ)
  have E : ∀ φ c, Tendsto (A q φ) U (𝓝 c) → M φ = c := fun φ c h => h.limUnder_eq
  have T : ∀ φ, Bd φ → Tendsto (A q φ) U (𝓝 (M φ)) := fun φ ⟨C, hC⟩ => by
    obtain ⟨x, -, hx⟩ := isCompact_iff_ultrafilter_le_nhds'.1 (isCompact_closedBall (0 : ℂ) (|C| * (‖c₁‖ + 1))) (U.map (A q φ)) (by
      refine Ultrafilter.mem_map.2 (hU ?_)
      filter_upwards [A_norm hq hs hC, h1.norm.eventually_lt_const (lt_add_one _)] with σ a b
      exact mem_closedBall_zero_iff.2 (a.trans (mul_le_mul_of_nonneg_left b.le (abs_nonneg C))))
    rw [E φ x hx]
    exact hx
  have ae : ∀ φ ψ, Bd φ → φ =ᶠ[cofinite] ψ → M φ = M ψ := fun φ ψ a e => by
    have t := ((A_ae hq hs a e).mono_left hU).add (T φ a)
    simp only [sub_add_cancel, zero_add] at t
    exact (E ψ _ t).symm
  refine ⟨M, fun φ c _ h => E φ c (h.mono_left hU), fun φ ψ a b => E _ _ (((T φ a).add (T ψ b)).congr' (hU (A_add hq hs a b))),
    fun c φ a => E _ _ (((T φ a).const_mul c).congr fun σ => (A_mul c φ σ).symm),
    fun φ a => E _ _ (((Complex.continuous_conj.tendsto _).comp (T φ a)).congr fun σ => (A_conj φ σ).symm), ae, fun φ ψ a b l => ?_, fun φ a p => ?_⟩
  · let χ : ι → ℂ := fun v => if (φ v).re ≤ (ψ v).re then ψ v else φ v
    have bχ : Bd χ := by
      obtain ⟨C, hC⟩ := a
      obtain ⟨C', hC'⟩ := b
      refine ⟨max C C', fun v => ?_⟩
      simp only [χ]
      split_ifs
      · exact (hC' v).trans (le_max_right _ _)
      · exact (hC v).trans (le_max_left _ _)
    rw [ae ψ χ b (l.mono fun v hv => by simp [χ, hv])]
    refine le_of_tendsto_of_tendsto ((Complex.continuous_re.tendsto _).comp (T φ a)) ((Complex.continuous_re.tendsto _).comp (T χ bχ))
      (hU (A_le hq hs a bχ fun v => ?_))
    simp only [χ]
    split_ifs with h
    · exact h
    · exact le_rfl
  · refine hasPositiveUpperMean_iff_frequently.2 ⟨(M φ).re / 2, half_pos p, Frequently.filter_mono (Eventually.frequently ?_) hU⟩
    exact (((Complex.continuous_re.tendsto _).comp (T φ a)).eventually_const_lt (half_lt_self p)).mono fun σ h => h.le
end

theorem IsGeneralisedDirichletMean.sum {M : (ι → ℂ) → ℂ} (L : IsGeneralisedDirichletMean q M) (κ : Type) (s : Finset κ) (a : κ → ℂ) (φ : κ → ι → ℂ) (b : ∀ i ∈ s, Bd (φ i)) :
    M (∑ i ∈ s, a i • φ i) = ∑ i ∈ s, a i * M (φ i) := by
  classical
  suffices Bd (∑ i ∈ s, a i • φ i) ∧ M (∑ i ∈ s, a i • φ i) = ∑ i ∈ s, a i * M (φ i) from this.2
  induction s using Finset.induction_on with
  | empty =>
    have z : Bd (0 : ι → ℂ) := ⟨0, fun _ => norm_zero.le⟩
    have e := L.add 0 0 z z
    rw [add_zero] at e
    exact ⟨z, left_eq_add.1 e⟩
  | insert i s hi ih =>
    obtain ⟨⟨C', hC'⟩, e⟩ := ih fun j hj => b j (Finset.mem_insert_of_mem hj)
    obtain ⟨C, hC⟩ := b i (Finset.mem_insert_self i s)
    have h : ∀ v, ‖(a i • φ i) v‖ ≤ ‖a i‖ * C := fun v => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hC v) (norm_nonneg _))
    rw [Finset.sum_insert hi, Finset.sum_insert hi, L.add _ _ ⟨_, h⟩ ⟨_, hC'⟩, e, ← L.mul _ _ ⟨_, hC⟩]
    exact ⟨⟨_, fun v => (norm_add_le _ _).trans (add_le_add (h v) (hC' v))⟩, rfl⟩

end UnramifiedPlaces.PotentialAutomorphy.Means
