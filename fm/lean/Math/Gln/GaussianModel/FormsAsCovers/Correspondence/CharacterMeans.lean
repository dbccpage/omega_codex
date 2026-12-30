import Gln.GaussianModel.FormsAsCovers.Correspondence.ShortIntervalPrimeSums
import Gln.GaussianModel.FormsAsCovers.Correspondence.PrimeMeans
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.TestFunctions

noncomputable section
namespace FormsAsCovers.Close
open GaussianFoundations Filter Topology MeasureTheory
open GaussianFoundations.Zeros (haar Irr polys flowTestFunctions integrable_haar)
open GaussianFoundations.Ideles (Place pnorm DegOne)
variable {F : Type} [Field F] [NumberField F] {Z : Flow} {Fr : DegOne F → Z} {b : Place F → ℝ} {φ ψ : Z → ℝ} {R B : ℝ}

theorem classMean_eq (φ : Z → ℝ) (θ : Z) : classMean φ θ = ∫ g, φ (g * θ * (g : Z)⁻¹) ∂haar Z := by
  have := Zeros.integral_pos_mul (Z := Z) ((Set.Icc 0 1).indicator 1) (c := fun g => φ (g * θ * g⁻¹)) fun t z => by
    rw [mul_assoc (Z.real t), Z.real_comm, Z.real_comm]; congr 1; group
  rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_mul] at this
  rw [← this, classMean, ← integral_indicator (Z.measurable_pos measurableSet_Icc)]
  simp [Set.indicator]

def SupportedInSlab (R : ℝ) (φ : Z → ℝ) : Prop := ∀ z, R < |Z.pos z| → φ z = 0

theorem exists_supportedInSlab (k : HasCompactSupport φ) : ∃ R, SupportedInSlab R φ :=
  (k.bddAbove_image Z.continuous_pos.abs.continuousOn).imp fun _ b z l => image_eq_zero_of_notMem_tsupport fun m => (b ⟨z, m, rfl⟩).not_gt l

theorem SupportedInSlab.compact (h : SupportedInSlab R φ) : HasCompactSupport φ := .intro (Z.isCompact_setOf_pos_mem_Icc (-R) R) fun z n => h z (not_le.1 (mt abs_le.1 n))

theorem compact_shift (k : HasCompactSupport φ) (σ) : HasCompactSupport (Z.shift σ φ) := k.comp_homeomorph (.mulRight σ⁻¹)

theorem compact_smul (k : HasCompactSupport φ) (r : ℝ) : HasCompactSupport (r • φ) := k.mono (Function.support_const_smul_subset r φ)

theorem haar_re {f : Z.ker → ℂ} (c : Continuous f) : ∫ g, (f g).re ∂haar Z = (∫ g, f g ∂haar Z).re := integral_re (integrable_haar c)

@[fun_prop] theorem continuous_shift (c : Continuous φ) (σ) : Continuous (Z.shift σ φ) := by unfold Flow.shift; fun_prop

theorem mean_smul (r : ℝ) : mean Fr b (r • φ) = r * mean Fr b φ := by
  simp only [mean, classMean, Pi.smul_apply, smul_eq_mul, integral_const_mul, ← tsum_mul_left]; congr! 2; ring

variable (pos : ∀ v, Z.pos (Fr v) = Real.log (pnorm v.1))
include pos

theorem summable_mean (k : HasCompactSupport φ) (g : DegOne F → ℝ) : Summable fun v => g v * classMean φ (Fr v) := by
  obtain ⟨R, h⟩ := exists_supportedInSlab k
  refine summable_zero.congr_cofinite <| (tendsto_log.eventually_gt_atTop R).mono fun v l => ?_
  simp [classMean, fun g => h (g * Fr v * g⁻¹) (lt_abs.2 (.inl (by simpa [pos] using l)))]

theorem mean_add (c : Continuous φ) (k : HasCompactSupport φ) (c' : Continuous ψ) (k' : HasCompactSupport ψ) :
    mean Fr b (φ + ψ) = mean Fr b φ + mean Fr b ψ := by
  refine (tsum_congr fun v => ?_).trans ((summable_mean pos k _).tsum_add (summable_mean pos k' _))
  simp only [classMean_eq, Pi.add_apply]
  rw [integral_add (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop)), mul_add]

theorem mean_sum {ι : Type} (s : Finset ι) {φ : ι → Z → ℝ} (c : ∀ i, Continuous (φ i)) (k : ∀ i, HasCompactSupport (φ i)) :
    mean Fr b (∑ i ∈ s, φ i) = ∑ i ∈ s, mean Fr b (φ i) := by
  refine (tsum_congr fun v => ?_).trans (Summable.tsum_finsetSum fun i _ => summable_mean pos (k i) _)
  simp only [classMean_eq, Finset.sum_apply]
  rw [integral_finsetSum _ fun i _ => integrable_haar (by fun_prop), Finset.mul_sum]

theorem mean_far (w : Weights) (c : Continuous φ) (k : HasCompactSupport φ) (L) :
    mean Fr b (w.far L φ) = ∑ j, w.c L j * mean Fr b (Z.shift (Z.real ((j.1 + 1) * L)) φ) := by
  rw [Weights.far, mean_sum pos _ (fun _ => by fun_prop) fun _ => compact_smul (compact_shift k _) _]
  simp only [mean_smul]

theorem mean_near (le : ∀ v, |b v| ≤ B) (R : ℝ) {ε : ℝ} (e : 0 < ε) : ∀ᶠ δ in 𝓝 0, ∀ᶠ x in atTop, ∀ ⦃φ ψ : Z → ℝ⦄, Continuous φ → Continuous ψ →
    SupportedInSlab R φ → SupportedInSlab R ψ → (∀ z, |φ z - ψ z| ≤ δ) → |mean Fr b (Z.shift (Z.real x) φ) - mean Fr b (Z.shift (Z.real x) ψ)| ≤ ε := by
  let u (t : ℝ) := max 0 (R + 1 - |t|)
  have k : HasCompactSupport u := .intro (isCompact_closedBall 0 (R + 1)) fun t n => by simp at n; simpa [u] using n.le
  have t := tendsto_smooth (F := F) (g := fun _ => 1) (r := 1) Automorphic.Primes.mean_one (by simp) (by fun_prop) k
  filter_upwards [(Continuous.tendsto' (f := fun δ : ℝ => B * δ * (1 * ∫ t, u t)) (by fun_prop) 0 0 (by simp)).eventually_lt_const e] with δ small
  filter_upwards [(t.const_mul (B * δ)).eventually_le_const small] with x l φ ψ c c' s s' near
  have d : SupportedInSlab R (φ - ψ) := fun z l => by simp [s z l, s' z l]
  rw [← sub_add_cancel φ ψ, Flow.shift_add, mean_add pos (continuous_shift (c.sub c') _) (compact_shift d.compact _) (by fun_prop) (compact_shift s'.compact _),
    add_sub_cancel_right]
  refine (tsum_of_norm_bounded (E := ℝ) ((summable_window k _ x).hasSum.mul_left (B * δ)) fun v => ?_).trans l
  have p : 0 ≤ δ := (abs_nonneg _).trans (near 1)
  have : ‖classMean (Z.shift (Z.real x) (φ - ψ)) (Fr v)‖ ≤ δ * u (Real.log (pnorm v.1) - x) := by
    rw [classMean_eq]
    refine (norm_integral_le_of_norm_le_const (C := δ * u (Real.log (pnorm v.1) - x)) (.of_forall fun g => ?_)).trans (by simp)
    obtain out | inside := lt_or_ge R |Real.log (pnorm v.1) - x|
    · rw [Flow.shift, d _ (by simpa [pos, sub_eq_add_neg] using out), norm_zero]; positivity
    · exact (near _).trans (le_mul_of_one_le_right p (le_max_of_le_right (by linarith)))
  have q := (abs_nonneg _).trans (le v)
  have w := weight_nonneg v
  rw [← weight, norm_mul, norm_mul, Real.norm_of_nonneg w, Real.norm_eq_abs (b v)]
  grw [this, le]
  exact le_of_eq (by ring)

theorem mean_product {u : ℝ → ℝ} (k : HasCompactSupport u) {p : Z → ℂ} (m : p ∈ polys Z) (x) :
    mean Fr b (Z.shift (Z.real x) fun z => u (Z.pos z) * (p z).re) = (window (fun v => b v * ∫ g, p (g * Fr v * (g : Z)⁻¹) ∂haar Z) (u ·) x).re := by
  rw [window, Complex.re_tsum (summable_window (u := fun t => (u t : ℂ)) (k.comp_left Complex.ofReal_zero) _ _)]
  refine tsum_congr fun v => ?_
  have c := polys.continuous m
  have e := haar_re (Z := Z) (f := fun g => p (g * Fr v * (g : Z)⁻¹)) (by fun_prop)
  have r z : p (z * (Z.real x)⁻¹) = p z := by rw [← Z.real_neg, ← Z.real_comm, polys.real_mul m]
  rw [← weight]
  simp [classMean_eq, Flow.shift, pos, r, integral_const_mul, e, sub_eq_add_neg]; ring

theorem spreads_of_windows (le : ∀ v, |b v| ≤ B) {m : ℝ} (h : ∀ χ ∈ Irr Z, Windows (fun v => b v * χ (Fr v)) (m * ∫ g, χ g ∂haar Z)) : Spreads Fr b m := by
  have span {χ} (s : χ ∈ Submodule.span ℂ (Irr Z)) : Continuous χ ∧ Windows (fun v => b v * χ (Fr v)) (m * ∫ g, χ g ∂haar Z) := by
    induction s using Submodule.span_induction with
    | mem χ i => exact ⟨Irr.continuous i, h χ i⟩
    | zero => exact ⟨continuous_const, by simpa using windows_zero⟩
    | add χ η _ _ p q =>
      obtain ⟨c, p⟩ := p; obtain ⟨d, q⟩ := q
      refine ⟨c.add d, (p.add q).congr (by simp [mul_add]) ?_⟩
      rw [← mul_add, ← integral_add (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop))]; rfl
    | smul z χ _ p => exact ⟨p.1.const_smul z, (p.2.mul z).congr (by simp [mul_left_comm]) (by simp [integral_const_mul, mul_left_comm])⟩
  have test {φ} (t : φ ∈ flowTestFunctions Z) : Tendsto (fun x => mean Fr b (Z.shift (Z.real x) φ)) atTop (𝓝 (m * ∫ z, φ z)) := by
    induction t using flowTestFunctions.induction with
    | gen u p d k s =>
      have c := polys.continuous s
      have t := (span (polys.mean_conj s)).2 (u := (u ·)) (Complex.continuous_ofReal.comp d.continuous) (k.comp_left Complex.ofReal_zero)
      have conj (g : Z.ker) : ∫ z, p (g * z * (g : Z)⁻¹) ∂haar Z = ∫ z, p z ∂haar Z :=
        (integral_mul_left_eq_self (fun z : Z.ker => p (z * g⁻¹ : Z.ker)) g).trans (integral_mul_right_eq_self (fun z : Z.ker => p z) g⁻¹)
      have e := haar_re (Z := Z) (f := (p ·)) (by fun_prop)
      rw [integral_integral_swap_of_hasCompactSupport (by unfold Function.uncurry; fun_prop) (.of_compactSpace _)] at t
      simp only [conj] at t
      rw [Zeros.integral_pos_mul u (c := fun z => (p z).re) (by simp [polys.real_mul s])]
      simpa [mean_product pos k s, integral_complex_ofReal, e, Function.comp_def, mul_assoc, mul_comm (∫ t, u t)] using
        (Complex.continuous_re.tendsto _).comp t
    | add φ ψ s t p q =>
      simp only [Flow.shift_add, mean_add pos (continuous_shift (flowTestFunctions.continuous s) _) (compact_shift (flowTestFunctions.compact s) _)
        (continuous_shift (flowTestFunctions.continuous t) _) (compact_shift (flowTestFunctions.compact t) _), integral_add' (flowTestFunctions.isBdd s).integrable (flowTestFunctions.isBdd t).integrable, mul_add]
      exact p.add q
  refine fun φ c k => Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨R, sub⟩ := (k.image Z.continuous_pos).isBounded.subset_ball 0
  rw [Set.image_subset_iff] at sub
  have slab {φ : Z → ℝ} (h : tsupport φ ⊆ Z.pos ⁻¹' Metric.ball 0 R) : SupportedInSlab R φ := fun z l =>
    image_eq_zero_of_notMem_tsupport fun m => l.not_gt (by simpa using h m)
  have third : 0 < ε / 3 := by positivity
  obtain ⟨δ, p, near, small⟩ := ((mean_near pos le R third).and <| (Continuous.tendsto' (f := fun δ : ℝ => |m| * (δ * volume.real (Z.pos ⁻¹' Metric.ball 0 R)))
    (by fun_prop) 0 0 (by simp)).eventually_lt_const third).exists_gt
  obtain ⟨ψ, t, sub', close⟩ := flowTestFunctions.dense c k Metric.isOpen_ball sub p
  have d z : |φ z - ψ z| ≤ δ := by have := close z; grind
  have i : |m * (∫ z, φ z) - m * ∫ z, ψ z| < ε / 3 := by
    rw [← mul_sub, abs_mul, ← integral_sub (c.integrable_of_hasCompactSupport k) (flowTestFunctions.isBdd t).integrable,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Z.pos ⁻¹' Metric.ball 0 R) fun z n => by
        rw [image_eq_zero_of_notMem_tsupport (mt (@sub z) n), image_eq_zero_of_notMem_tsupport (mt (@sub' z) n), sub_self]]
    exact (mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const (E := ℝ) (by simp [Z.volume_preimage_pos measurableSet_ball, -ENNReal.ofReal_mul])
      fun z _ => d z) (abs_nonneg m)).trans_lt small
  filter_upwards [near, Metric.tendsto_nhds.1 (test t) _ third] with x near l
  have := near c (flowTestFunctions.continuous t) (slab sub) (slab sub') d
  rw [Real.dist_eq] at *
  grind

end FormsAsCovers.Close
