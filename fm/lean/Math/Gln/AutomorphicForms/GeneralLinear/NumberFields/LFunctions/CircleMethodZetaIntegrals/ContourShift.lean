import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LaplaceTransformBound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Kernels
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.AdelicHeights

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
variable {E : Type} [Field E] [NumberField E] {r r' n : ℕ}

open VerticalLineIntegral KernelSupportBounds ActionOperators in
theorem s_line : St_line E := by
  intro a ha n hn θ hθ r hr 𝒜 hcont φ R η hφ hR hη hs
  obtain ⟨B, hB⟩ := hcont φ hφ
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hB
  obtain ⟨Ck, hker⟩ := s_ker (E := E) r hr n hn φ R hφ hR
  obtain ⟨T, hT⟩ := hs.isCompact.isBounded.bddAbove
  obtain ⟨Cη, hCη⟩ := hη.continuous.bounded_above_of_compact_support hs
  refine ⟨θ * (k₀ + 1) + B, fun σ hσ => ?_⟩
  set k := k₀ + ⌈σ⌉₊ with hk
  obtain ⟨C, hC⟩ := hk₀ k (by omega)
  have hk1 : σ ≤ k := by rw [hk]; push_cast; linarith [Nat.le_ceil σ, Nat.cast_nonneg (α := ℝ) k₀]
  have hk2 : (k : ℝ) ≤ σ + (k₀ + 1) := by rw [hk]; push_cast; linarith [Nat.ceil_lt_add_one hσ]
  set d : ℝ := (r - 1) / 2 - R with hd
  set c : ℝ := 1 / 2 - k + d with hc
  set x₀ : ℝ := |Ck| + |T|
  have hx₀ : 0 ≤ x₀ := by positivity
  set L : ℝ := (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖lap η (c + t * Complex.I)‖ with hL
  have hL0 : 0 ≤ L := mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨(|C| * L + 1) * Real.exp ((σ - c) * x₀), by positivity, fun ξ x α hα f hf hf1 g => ?_⟩
  obtain ⟨-, κ, hκ, hops⟩ := hker a ξ ha
  have hfb : Bc f := by
    obtain ⟨⟨S, hS⟩, -⟩ := hf
    exact ⟨hS.1.1, 1, hf1⟩
  have hq := one_le_heights ξ n
  have hF : Bc fun y => η (detPos y - detPos g - x) * f y := by
    refine ⟨(hη.continuous.comp ((continuous_detPos.sub continuous_const).sub continuous_const)).mul hfb.1, Cη * 1, fun y => ?_⟩
    rw [norm_mul]; exact mul_le_mul (hCη _) (hf1 _) (norm_nonneg _) ((norm_nonneg _).trans (hCη 0))
  have e0 : ops a φ R ξ n (fun y => η (detPos y - detPos g - x) * f y) g = ∫ y, η (detPos y - x) * (κ y * f (g * y)) ∂.haar := by
    have := hops _ hF 0 le_rfl
    rw [add_zero] at this
    rw [this, act]
    congr 1; ext y
    rw [Grand.Jacquet.power_zero, detPos_mul, add_sub_cancel_left]; ring
  rw [e0]
  by_cases hx : x < -x₀
  · have : ∀ y, η (detPos y - x) * (κ y * f (g * y)) = 0 := fun y => by
      by_contra h
      have h1 := hT (subset_tsupport _ (left_ne_zero_of_mul h))
      have h2 := hκ.low y (left_ne_zero_of_mul (right_ne_zero_of_mul h))
      linarith [le_abs_self Ck, le_abs_self T]
    simp only [this, integral_zero, norm_zero]
    positivity
  obtain ⟨J, hJ, ⟨σ₀, hJ1⟩, hJ2⟩ := hC ξ α hα f g hf hf1
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hcσ : c ≤ -σ := by linarith
  set b : ℝ := |σ₀| + |d| + 1
  have hb1 : σ₀ < b := by linarith [le_abs_self σ₀, abs_nonneg d]
  have hb2 : 0 ≤ b + d := by linarith [abs_nonneg σ₀, neg_abs_le d]
  have hb3 : 1 / 2 - (k : ℝ) < b := by linarith [abs_nonneg σ₀, abs_nonneg d]
  have key := main hη hs (μ := Measure.haar) (l := detPos) continuous_detPos.measurable (u := fun y => κ y * f (g * y))
    (d := d) hb3 (by
      have := int_mul (good_power hκ (w := (b + d : ℝ)) (by rwa [Complex.ofReal_re])) hfb g
      simpa only [power, mul_assoc] using this) hJ (fun s h => by
      have e : s + ((r : ℂ) - 1) / 2 = R + (s + d) := by rw [hd]; push_cast; ring
      rw [hJ1 s (h ▸ hb1), e, hops f hfb _ (by rwa [Complex.add_re, Complex.ofReal_re, h]), act]
      simp only [power, mul_assoc]) hJ2 x
  refine key.trans ?_
  rw [← hc, ← hL]
  have h1 : hts ξ n ^ (θ * k + B) ≤ hts ξ n ^ (θ * σ + (θ * (k₀ + 1) + B)) :=
    Real.rpow_le_rpow_of_exponent_le hq (by nlinarith)
  have h2 : Real.exp (c * x) ≤ Real.exp ((σ - c) * x₀) * Real.exp (-σ * |x|) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith
  calc C * hts ξ n ^ (θ * k + B) * Real.exp (c * x) * L
      ≤ |C| * hts ξ n ^ (θ * σ + (θ * (k₀ + 1) + B)) * (Real.exp ((σ - c) * x₀) * Real.exp (-σ * |x|)) * L := by
        gcongr
        exact le_abs_self C
    _ = (|C| * L) * Real.exp ((σ - c) * x₀) * hts ξ n ^ (θ * σ + (θ * (k₀ + 1) + B)) * Real.exp (-σ * |x|) := by ring
    _ ≤ _ := by gcongr; linarith

end GeneralLinearForms.Arcs
