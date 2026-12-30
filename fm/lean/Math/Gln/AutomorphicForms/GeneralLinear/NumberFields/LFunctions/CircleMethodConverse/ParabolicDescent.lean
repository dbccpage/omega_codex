import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.DescentIntegralFormula
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.AdelicHeights

set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
namespace GeneralLinearForms.Arcs
variable {E : Type} [Field E] [NumberField E] {r r' n : ℕ}

namespace ParabolicDescent
variable {Ω : Set (GA (r + r') E)} {φ : RealMat (r + r') (r + r') E → ℂ} {φ₁ : RealMat r r E → ℂ} {φ₂ : RealMat r' r' E → ℂ} {Φ : Mat r r' E → ℂ}

theorem int_weight {ι : Type} [Fintype ι] {F : (ι → Adele E) → ℂ} (h : Rapid F) (k : ℕ) :
    Integrable (fun y : ι → Adele E => (1 + ‖fun i => arch (y i)‖) ^ k * ‖F y‖) := by
  have hc : Continuous fun y : ι → Adele E => (1 + ‖fun i => arch (y i)‖) ^ k :=
    (continuous_const.add (continuous_pi fun i => continuous_arch.comp (continuous_apply i)).norm).pow k
  have hn : ∀ y : ι → Adele E, ‖(((1 + ‖fun i => arch (y i)‖) ^ k : ℝ) : ℂ) * F y‖ = (1 + ‖fun i => arch (y i)‖) ^ k * ‖F y‖ := fun y => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have : Rapid fun y : ι → Adele E => (((1 + ‖fun i => arch (y i)‖) ^ k : ℝ) : ℂ) * F y := by
    refine ⟨(Complex.continuous_ofReal.comp hc).mul h.1, h.2.imp fun N hN => ⟨hN.1, fun y hy => hN.2 y (right_ne_zero_of_mul hy)⟩, fun l => ?_⟩
    obtain ⟨C, hC⟩ := h.3 (l + k)
    exact ⟨C, fun y => by rw [hn, ← mul_assoc, ← pow_add]; exact hC y⟩
  simpa only [hn] using this.integrable.norm

theorem pow_rpow_le {x A : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (d : ℕ) : ((1 + x) ^ d) ^ A ≤ (1 + x) ^ (d * ⌈A⌉₊) := by
  rw [pow_mul, ← Real.rpow_natCast _ ⌈A⌉₊]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by linarith)) (Nat.le_ceil A)

theorem descentIntegrand_le (hΩ : IsCompact Ω) (hφ : Bump φ) (hΦ : IsBruhat Φ) (R : ℂ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ b : Y (r + r') E → ℝ, Integrable b ∧ (∀ y, 0 ≤ b y) ∧ ∀ κ ∈ Ω, ∀ ξ (z : GA (r + r') E × Y (r + r') E), z.1 ∈ Ω →
      ‖cf φ Φ R κ ξ z‖ * (ht (b11 (zeta κ ξ z)) * ht (b22 (zeta κ ξ z))) ^ A ≤ ht ξ ^ A * b z.2 := by
  have hr := rapid_hat (bruhat_cell hφ)
  obtain ⟨D, hD0, hD⟩ := hr.2
  obtain ⟨D', hD0', hD'⟩ := (rapid_hat hΦ).2
  obtain ⟨C₁, h₁⟩ := (s_ht (E := E)).block r r' D' hD0'
  obtain ⟨C₂, h₂⟩ := (s_ht (E := E)).move (r + r') D _ hD0 (hΩ.union hΩ.inv)
  set d := (r + r') * Module.finrank ℚ E
  obtain ⟨C₃, h₃⟩ := (rapid_hat hΦ).3 (d * ⌈A⌉₊)
  obtain ⟨C₄, h₄⟩ := (hΩ.inv.mul hΩ).exists_bound_of_continuousOn (Grand.Edge.continuous_power R).continuousOn
  refine ⟨_, (int_weight hr (d * ⌈A⌉₊)).const_mul (|C₄| * |C₃| * (|C₁| * |C₂|) ^ A), fun y => by positivity, fun κ hκ ξ z hz => ?_⟩
  have hξ := zero_le_one.trans (one_le_ht ξ)
  by_cases h0 : cf φ Φ R κ ξ z = 0
  · rw [h0, norm_zero, zero_mul]; positivity
  set ζ := zeta κ ξ z with hζ
  have f1 : Fits D (of z.2.curry) := fun i j => hD z.2 (right_ne_zero_of_mul (left_ne_zero_of_mul h0)) (i, j)
  have f2 : Fits D' (b21 ζ) := fun i j => by
    have := hD' (Constant.flat (-b21 ζ)) (right_ne_zero_of_mul h0) (i, j)
    simpa [Constant.flat] using this
  have g1 := h₁ (b11 ζ) (b22 ζ) (b12 ζ) (b21 ζ) f2
  rw [blocks_b] at g1
  have g2 : ht ζ ≤ _ := h₂ z.1 (.inl hz) κ⁻¹ (.inr (Set.inv_mem_inv.2 hκ)) ξ _ f1
  have g3 : (1 + ‖realMat (b21 ζ)‖) ^ (d * ⌈A⌉₊) * ‖hat Φ (-b21 ζ)‖ ≤ |C₃| := by
    refine le_trans (le_of_eq ?_) ((h₃ (Constant.flat (-b21 ζ))).trans (le_abs_self _))
    rw [← norm_neg (realMat (b21 ζ))]
    congr 4
    funext p; simp [Constant.flat, realMat]
  have g4 : ‖power R (κ⁻¹ * z.1)‖ ≤ |C₄| := (h₄ _ (Set.mul_mem_mul (Set.inv_mem_inv.2 hκ) hz)).trans (le_abs_self _)
  have hζ0 := zero_le_one.trans (one_le_ht ζ)
  have g5 : ht (b11 ζ) * ht (b22 ζ) ≤ (|C₁| * |C₂|) * (1 + ‖realMat (b21 ζ)‖) ^ d * (1 + ‖realMat (of z.2.curry)‖) ^ d * ht ξ :=
    calc _ ≤ |C₁| * (1 + ‖realMat (b21 ζ)‖) ^ d * ht ζ := g1.trans (by gcongr; exact le_abs_self _)
      _ ≤ |C₁| * (1 + ‖realMat (b21 ζ)‖) ^ d * (|C₂| * (1 + ‖realMat (of z.2.curry)‖) ^ d * ht ξ) := by
        gcongr; exact g2.trans (by gcongr; exact le_abs_self _)
      _ = _ := by ring
  have g6 := Real.rpow_le_rpow (mul_nonneg (zero_le_one.trans (one_le_ht _)) (zero_le_one.trans (one_le_ht _))) g5 hA
  rw [Real.mul_rpow (x := _ * _ ^ d) (by positivity) hξ, Real.mul_rpow (x := _ * _ ^ d) (by positivity) (by positivity),
    Real.mul_rpow (x := |C₁| * |C₂|) (by positivity) (by positivity)] at g6
  have g7 := pow_rpow_le (norm_nonneg (realMat (b21 ζ))) hA d
  have g8 := pow_rpow_le (norm_nonneg (realMat (of z.2.curry))) hA d
  rw [cf, norm_mul, norm_mul, ← hζ]
  calc _ ≤ |C₄| * ‖hat (cellTest φ ∅ 1 0) (of z.2.curry)‖ * ‖hat Φ (-b21 ζ)‖ *
        ((|C₁| * |C₂|) ^ A * (1 + ‖realMat (b21 ζ)‖) ^ (d * ⌈A⌉₊) * (1 + ‖realMat (of z.2.curry)‖) ^ (d * ⌈A⌉₊) * ht ξ ^ A) := by
        gcongr ?_ * _ * _ * ?_
        · exact Real.rpow_nonneg (mul_nonneg (zero_le_one.trans (one_le_ht _)) (zero_le_one.trans (one_le_ht _))) _
        · exact g6.trans (by gcongr)
    _ = ht ξ ^ A * (|C₄| * ((1 + ‖realMat (b21 ζ)‖) ^ (d * ⌈A⌉₊) * ‖hat Φ (-b21 ζ)‖) * (|C₁| * |C₂|) ^ A *
        ((1 + ‖realMat (of z.2.curry)‖) ^ (d * ⌈A⌉₊) * ‖hat (cellTest φ ∅ 1 0) (of z.2.curry)‖)) := by ring
    _ ≤ ht ξ ^ A * (|C₄| * |C₃| * (|C₁| * |C₂|) ^ A *
        ((1 + ‖realMat (of z.2.curry)‖) ^ (d * ⌈A⌉₊) * ‖hat (cellTest φ ∅ 1 0) (of z.2.curry)‖)) := by gcongr

theorem isParabolicAutomorphicFunction_act {k f : GA (r + r') E → ℂ} (hk : Integrable k .haar) (hf : IsParabolicAutomorphicFunction f) : IsParabolicAutomorphicFunction (act k f) :=
  ⟨ActionOperators.isBoundedContinuous_act hk hf.1, fun t g => by simp only [act, mul_assoc, hf.2.1], fun γ δ g => by simp only [act, mul_assoc, hf.2.2]⟩
end ParabolicDescent

open ParabolicDescent in
theorem s_descent : St_descent E := by
  intro r hr r' hr' Ω φ ⟨hΩ, hu, _, ν, _, hν, hm⟩ hφ
  obtain ⟨φ₁, φ₂, Φ, h₁, h₂, hΦ, hcut⟩ := exists_cut hΩ hu hφ
  refine ⟨φ₁, φ₂, h₁, h₂, fun R A n hR hA => ?_⟩
  obtain ⟨b, hb, hb0, hle⟩ := descentIntegrand_le hΩ hφ hΦ R hA
  have hB : Integrable (fun z : GA (r + r') E × Y (r + r') E => b z.2) (ν.prod volume) := hb.comp_snd ν
  have hae : ∀ᵐ z ∂(ν.prod (volume : Measure (Y (r + r') E))), z.1 ∈ Ω :=
    (Measure.quasiMeasurePreserving_fst).ae (show ∀ᵐ g ∂ν, g ∈ Ω from hν)
  set C := ∫ z : GA (r + r') E × Y (r + r') E, b z.2 ∂(ν.prod volume) with hC
  have hC0 : 0 ≤ C := integral_nonneg fun z => hb0 _
  have hR₁ : r < ((R : ℂ) - r').re := by simp; linarith
  have hR₂ : r' < (R : ℂ).re := by
    have : (0 : ℝ) ≤ r := by positivity
    rw [Complex.ofReal_re]; linarith
  have hi : ∀ κ ∈ Ω, ∀ ξ, Integrable (cf φ Φ R κ ξ) (ν.prod volume) := fun κ hκ ξ =>
    (hB.const_mul (ht ξ ^ A)).mono' (continuous_descentIntegrand hφ hΦ R κ ξ).aestronglyMeasurable (hae.mono fun z hz => le_trans
      (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (one_le_ht _) (one_le_ht _)) hA)) (hle κ hκ ξ z hz))
  refine ⟨C ^ n, fun a f j j' Δ ha hf hΔ H κ hκ ξ => ?_⟩
  change ∀ κ ∈ Ω, ∀ ξ₁ ξ₂, nj j j' (iteratedLeviOperator a φ₁ φ₂ (R - r') R ξ₁ ξ₂ n fun m => f (levi m * κ)) ≤ _ at H
  induction n generalizing f Δ with
  | zero => exact (H κ hκ 0 0).trans (le_of_eq (by simp [hts]))
  | succ i ih =>
    have hk := ker_ker (by omega) hφ (R := R) (by exact_mod_cast hR) (ha i) (ξ i)
    have hξ := zero_le_one.trans (one_le_ht (ξ i))
    refine (ih (act (ker (a i) φ R (ξ i)) f) (C * Δ * ht (ξ i) ^ A) (isParabolicAutomorphicFunction_act hk.2 hf) (by positivity) fun κ hκ ξ₁ ξ₂ => ?_).trans (le_of_eq ?_)
    · have k₁ := fun l ζ => ker_ker hr h₁ hR₁ (ha l) ζ
      have k₂ := fun l ζ => ker_ker hr' h₂ hR₂ (ha l) ζ
      have hP := isBoundedMeasurable_part hr hr' h₁ h₂ hR₁ hR₂ (ha i) κ (ξ i) hf.1
      have hQ := mul_nonneg (zero_le_one.trans (one_le_heights ξ₁ i)) (zero_le_one.trans (one_le_heights ξ₂ i))
      rw [funext (act_eq hr hr' hu hφ h₁ h₂ hΦ hcut hκ (ha i) (R := R) hR (ξ i) hν hm (hi κ hκ _) hf),
        funext (twos_integral_comm (hi κ hκ _) (fun l => k₁ l _) (fun l => k₂ l _) i hP)]
      refine (nj_integral_le_lintegral (continuous_descentIntegrand hφ hΦ R κ (ξ i)).measurable (mb_twos_param (fun l => k₁ l _) (fun l => k₂ l _) i hP).1 j j').trans ?_
      have : C * Δ * ht (ξ i) ^ A * (hts ξ₁ i * hts ξ₂ i) ^ A =
          ∫ z : GA (r + r') E × Y (r + r') E, Δ * (hts ξ₁ i * hts ξ₂ i) ^ A * ht (ξ i) ^ A * b z.2 ∂(ν.prod volume) := by
        rw [integral_const_mul]; ring
      rw [this, ofReal_integral_eq_lintegral_ofReal (hB.const_mul _) (.of_forall fun z => by have := hb0 z.2; positivity)]
      refine lintegral_mono_ae (hae.mono fun z hz => ?_)
      rw [part, twos_two_eq_twos_update_succ (fun l => k₂ l _) i (k₁ i _) (k₂ i _)
        ((isBoundedMeasurable_levi_mul hf.1).comp (u := fun x => (z.1, x)) (measurable_const.prodMk measurable_id))]
      refine (mul_le_mul_right (H z.1 hz _ _) _).trans ?_
      rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (norm_nonneg _), hts_update_succ, hts_update_succ, mul_mul_mul_comm,
        Real.mul_rpow hQ (mul_nonneg (zero_le_one.trans (one_le_ht _)) (zero_le_one.trans (one_le_ht _)))]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_left (hle κ hκ (ξ i) z hz) (show 0 ≤ Δ * (hts ξ₁ i * hts ξ₂ i) ^ A by positivity)
      linarith
    · rw [show hts ξ (i + 1) = hts ξ i * ht (ξ i) from Finset.prod_range_succ _ _, Real.mul_rpow (zero_le_one.trans (one_le_heights ξ i)) hξ]
      congr 1; ring

end GeneralLinearForms.Arcs
