import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Gln.Functoriality.SmallRank.LFunctions.ShiftedNonvanishing.Statements
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.Statement
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.InertPlaces
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseKernels.Kernels
import Gln.Functoriality.SmallRank.Parts.Part04
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.CentralIntegration
section
open Metric Set Filter Topology Complex
noncomputable section
namespace CyclicBaseChange.I.ThreeCirclesHartogs

theorem tc3 {h : ℂ → ℂ} {c z : ℂ} {r₁ r₂ A B : ℝ} (h1 : 0 < r₁) (h2 : r₁ < r₂)
    (hd : DiffContOnCl ℂ h (ball c r₂)) (hA : ∀ z ∈ sphere c r₁, ‖h z‖ ≤ A)
    (hB : ∀ z ∈ sphere c r₂, ‖h z‖ ≤ B) (hz1 : r₁ ≤ ‖z - c‖) (hz2 : ‖z - c‖ ≤ r₂) :
    ‖h z‖ ≤ A ^ (1 - Real.log (‖z - c‖ / r₁) / Real.log (r₂ / r₁)) *
      B ^ (Real.log (‖z - c‖ / r₁) / Real.log (r₂ / r₁)) := by
  have hr2 : 0 < r₂ := h1.trans h2
  have hq : 1 < r₂ / r₁ := (one_lt_div h1).2 h2
  set L := Real.log (r₂ / r₁) with hLdef
  have hL : 0 < L := Real.log_pos hq
  let φ : ℂ → ℂ := fun w => c + (r₁ : ℂ) * Complex.exp (w * (L : ℂ))
  have hn : ∀ w, ‖φ w - c‖ = r₁ * Real.exp (w.re * L) := by
    intro w
    simp only [φ, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Real.norm_eq_abs, abs_of_pos h1]
  have hexpL : Real.exp L = r₂ / r₁ := Real.exp_log (by positivity)
  have hlt : ∀ w : ℂ, w.re < 1 → r₁ * Real.exp (w.re * L) < r₂ := by
    intro w hw
    have : Real.exp (w.re * L) < Real.exp L := Real.exp_lt_exp.2 (by nlinarith)
    rw [hexpL] at this
    calc r₁ * Real.exp (w.re * L) < r₁ * (r₂ / r₁) := by gcongr
      _ = r₂ := by field_simp
  have hle : ∀ w : ℂ, w.re ≤ 1 → r₁ * Real.exp (w.re * L) ≤ r₂ := by
    intro w hw
    have : Real.exp (w.re * L) ≤ Real.exp L := Real.exp_le_exp.2 (by nlinarith)
    rw [hexpL] at this
    calc r₁ * Real.exp (w.re * L) ≤ r₁ * (r₂ / r₁) := by gcongr
      _ = r₂ := by field_simp
  have hφd : Differentiable ℂ φ := by fun_prop
  have hf : DiffContOnCl ℂ (h ∘ φ) (HadamardThreeLines.verticalStrip 0 1) := by
    refine hd.comp hφd.diffContOnCl ?_
    intro w hw
    have hw' : w.re < 1 := hw.2
    simp only [mem_ball, dist_eq_norm]
    rw [hn]; exact hlt w hw'
  have hcont : ContinuousOn h (closedBall c r₂) := by
    have := hd.continuousOn
    rwa [closure_ball c hr2.ne'] at this
  obtain ⟨K, hK⟩ := (isCompact_closedBall c r₂).exists_bound_of_continuousOn hcont
  have hbd : BddAbove ((norm ∘ (h ∘ φ)) '' HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨K, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hw' : w.re ≤ 1 := hw.2
    refine hK _ ?_
    simp only [mem_closedBall, dist_eq_norm]
    rw [hn]; exact hle w hw'
  have hzc : z - c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz1
    linarith
  set w₀ : ℂ := Complex.log ((z - c) / r₁) / L with hw₀
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hr1c : (r₁ : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have hφz : φ w₀ = z := by
    simp only [φ, hw₀]
    rw [div_mul_cancel₀ _ hLc, Complex.exp_log (div_ne_zero hzc hr1c)]
    field_simp
    ring
  have hre : w₀.re = Real.log (‖z - c‖ / r₁) / L := by
    rw [hw₀, Complex.div_ofReal_re, Complex.log_re]
    simp [abs_of_pos h1]
  have hmem : w₀ ∈ HadamardThreeLines.verticalClosedStrip 0 1 := by
    have h3 : 1 ≤ ‖z - c‖ / r₁ := (one_le_div h1).2 hz1
    have h4 : ‖z - c‖ / r₁ ≤ r₂ / r₁ := by gcongr
    refine ⟨?_, ?_⟩
    · rw [hre]; exact div_nonneg (Real.log_nonneg h3) hL.le
    · rw [hre]; exact (div_le_one hL).2 (Real.log_le_log (by linarith) h4)
  have := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' (h ∘ φ) (a := A) (b := B) hmem hf hbd
    (fun w hw => ?_) (fun w hw => ?_)
  · simpa [hφz, hre] using this
  · refine hA _ ?_
    have hw' : w.re = 0 := hw
    simp only [mem_sphere, dist_eq_norm]
    rw [hn, hw']; simp
  · refine hB _ ?_
    have hw' : w.re = 1 := hw
    simp only [mem_sphere, dist_eq_norm]
    rw [hn, hw', one_mul, hexpL]; field_simp

end CyclicBaseChange.I.ThreeCirclesHartogs
end
end
section
open Metric Set Filter Topology Complex MeasureTheory
noncomputable section
namespace CyclicBaseChange.I.ThreeCirclesHartogs

theorem young {b H θ r ρ : ℝ} (hb : 0 ≤ b) (hH : 1 ≤ H) (h0 : 0 < θ) (h1 : θ < 1) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) :
    b ^ (1 - θ) * H ^ (r * θ) ≤ b * H ^ ((r + ρ) * θ / (1 - θ)) + H ^ (-ρ) := by
  have hH0 : 0 < H := by linarith
  have h1θ : 0 < 1 - θ := by linarith
  set w := (r * θ + ρ) / (1 - θ) with hw
  have hwn : 0 ≤ w := by positivity
  by_cases hc : b ≤ H ^ (-w)
  · have : b ^ (1 - θ) ≤ (H ^ (-w)) ^ (1 - θ) := Real.rpow_le_rpow hb hc h1θ.le
    rw [← Real.rpow_mul hH0.le] at this
    have h2 : b ^ (1 - θ) * H ^ (r * θ) ≤ H ^ (-ρ) := by
      calc b ^ (1 - θ) * H ^ (r * θ) ≤ H ^ (-w * (1 - θ)) * H ^ (r * θ) := by gcongr
        _ = H ^ (-ρ) := by
          rw [← Real.rpow_add hH0]; congr 1; rw [hw]; field_simp; ring
    have h3 : 0 ≤ b * H ^ ((r + ρ) * θ / (1 - θ)) := by positivity
    linarith
  · push Not at hc
    have hbp : 0 < b := (Real.rpow_pos_of_pos hH0 _).trans hc
    have h4 : (H ^ (-w)) ^ θ ≤ b ^ θ := Real.rpow_le_rpow (by positivity) hc.le h0.le
    rw [← Real.rpow_mul hH0.le] at h4
    have h5 : b ^ (1 - θ) = b * (b ^ θ)⁻¹ := by
      rw [Real.rpow_sub hbp, Real.rpow_one, div_eq_mul_inv]
    have h6 : (b ^ θ)⁻¹ ≤ H ^ (w * θ) := by
      rw [inv_le_comm₀ (by positivity) (by positivity), ← Real.rpow_neg hH0.le]
      simpa using h4
    have h7 : b ^ (1 - θ) * H ^ (r * θ) ≤ b * H ^ ((r + ρ) * θ / (1 - θ)) := by
      rw [h5]
      calc b * (b ^ θ)⁻¹ * H ^ (r * θ) ≤ b * H ^ (w * θ) * H ^ (r * θ) := by gcongr
        _ = b * H ^ ((r + ρ) * θ / (1 - θ)) := by
          rw [mul_assoc, ← Real.rpow_add hH0]; congr 2; rw [hw]; field_simp; ring
    have h8 : 0 ≤ H ^ (-ρ) := by positivity
    linarith

theorem tcB {f : ℂ → ℂ} {c : ℂ} {R K b : ℝ} (hf : Differentiable ℂ f) (hR : 5 / 2 < R) (hK : 0 < K) (hb : 0 ≤ b)
    (h1 : ∀ z : ℂ, ‖z - c‖ ≤ R → ‖f z‖ ≤ K) (h2 : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 2 → ‖f z‖ ≤ b) {z : ℂ} (hz : ‖z - c‖ ≤ 5 / 2) :
    ‖f z‖ ≤ b ^ (1 - Real.log 5 / Real.log (2 * R)) * K ^ (Real.log 5 / Real.log (2 * R)) := by
  set θ := Real.log 5 / Real.log (2 * R) with hθ
  have hL5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hLR : Real.log 5 < Real.log (2 * R) := Real.log_lt_log (by norm_num) (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (hL5.trans hLR)).2 hLR
  have hθ0 : 0 < θ := div_pos hL5 (hL5.trans hLR)
  set A := min b K with hA
  have hA0 : 0 ≤ A := le_min hb hK.le
  have hAK : A ≤ K := min_le_right _ _
  have hAb : A ≤ b := min_le_left _ _
  have hin : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 2 → ‖f z‖ ≤ A := fun z hz =>
    le_min (h2 z hz) (h1 z (by linarith))
  have hfin : A ^ (1 - θ) * K ^ θ ≤ b ^ (1 - θ) * K ^ θ := by
    gcongr
  refine le_trans ?_ hfin
  by_cases hz2 : ‖z - c‖ ≤ 1 / 2
  · have h3 : A ^ θ ≤ K ^ θ := Real.rpow_le_rpow hA0 hAK hθ0.le
    calc ‖f z‖ ≤ A := hin z hz2
      _ = A ^ (1 - θ) * A ^ θ := by
        rw [← Real.rpow_add' hA0 (by simp)]; simp
      _ ≤ _ := by gcongr
  · push Not at hz2
    have key := tc3 (h := f) (c := c) (z := z) (r₁ := 1 / 2) (r₂ := R) (A := A) (B := K) (by norm_num) (by linarith)
      (hf.diffContOnCl) (fun w hw => hin w (by simpa [dist_eq_norm] using hw.le))
      (fun w hw => h1 w (by simpa [dist_eq_norm] using hw.le)) hz2.le (by linarith)
    set t := Real.log (‖z - c‖ / (1 / 2)) / Real.log (R / (1 / 2)) with ht
    have hRR : R / (1 / 2) = 2 * R := by ring
    have htθ : t ≤ θ := by
      rw [ht, hθ, hRR]
      refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) (hL5.trans hLR).le
    have ht0 : 0 ≤ t := by
      rw [ht, hRR]
      refine div_nonneg (Real.log_nonneg ?_) (hL5.trans hLR).le
      rw [le_div_iff₀ (by norm_num)]; linarith
    refine key.trans ?_
    have e1 : A ^ (1 - t) = A ^ (1 - θ) * A ^ (θ - t) := by
      rw [← Real.rpow_add' hA0 (by linarith)]; congr 1; ring
    have e2 : K ^ θ = K ^ (θ - t) * K ^ t := by
      rw [← Real.rpow_add hK]; congr 1; ring
    rw [e1, e2]
    have h4 : A ^ (θ - t) ≤ K ^ (θ - t) := Real.rpow_le_rpow hA0 hAK (by linarith)
    calc A ^ (1 - θ) * A ^ (θ - t) * K ^ t ≤ A ^ (1 - θ) * K ^ (θ - t) * K ^ t := by gcongr
      _ = _ := by ring

theorem meas_deriv {Y : Type} [MeasurableSpace Y] {f : ℂ → Y → ℂ} (hm : ∀ s, Measurable (f s))
    (hd : ∀ y, Differentiable ℂ (fun s => f s y)) (s₀ : ℂ) : Measurable (fun y => deriv (fun s => f s y) s₀) := by
  let u : ℕ → ℂ := fun n => s₀ + ((n : ℂ) + 1)⁻¹
  have hu : Tendsto u atTop (𝓝[≠] s₀) := by
    have h0 : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
      simpa [one_div] using this
    have h1 : Tendsto u atTop (𝓝 s₀) := by simpa [u] using tendsto_const_nhds.add h0
    refine tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n => ?_⟩
    have : ((n : ℂ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
    simpa [u] using this
  refine measurable_of_tendsto_metrizable (f := fun n y => slope (fun s => f s y) s₀ (u n)) (fun n => ?_) ?_
  · simp only [slope, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    exact ((hm _).sub (hm _)).const_mul _
  · rw [tendsto_pi_nhds]
    intro y
    exact ((hd y s₀).hasDerivAt.tendsto_slope).comp hu

end CyclicBaseChange.I.ThreeCirclesHartogs
end
end
section
open Metric Set Filter Topology Complex MeasureTheory
open scoped ENNReal
noncomputable section
namespace CyclicBaseChange.I.ThreeCirclesHartogs

theorem dom_diff {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {f : ℂ → Y → ℂ} {c : ℂ} {bd : Y → ℝ}
    (hm : ∀ s, Measurable (f s)) (hd : ∀ y, Differentiable ℂ (fun s => f s y)) (hbi : Integrable bd ν)
    (hb : ∀ᵐ y ∂ν, ∀ s : ℂ, ‖s - c‖ ≤ 5 / 2 → ‖f s y‖ ≤ bd y) :
    DifferentiableOn ℂ (fun s => ∫ y, f s y ∂ν) (ball c 2) ∧ ∀ s ∈ ball c 2, Integrable (f s) ν := by
  have hint : ∀ s : ℂ, ‖s - c‖ ≤ 5 / 2 → Integrable (f s) ν := fun s hs =>
    hbi.mono' (hm s).aestronglyMeasurable (hb.mono fun y hy => hy s hs)
  have hball : ∀ s ∈ ball c 2, ‖s - c‖ < 2 := fun s hs => by simpa [dist_eq_norm] using hs
  refine ⟨fun s₀ hs₀ => ?_, fun s hs => hint s (by linarith [hball s hs])⟩
  have h0 := hball s₀ hs₀
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := f)
    (F' := fun s y => deriv (fun s => f s y) s) (x₀ := s₀) (s := ball s₀ (1 / 4)) (bound := fun y => 4 * bd y)
    (ball_mem_nhds _ (by norm_num)) (Eventually.of_forall fun s => (hm s).aestronglyMeasurable)
    (hint s₀ (by linarith)) (meas_deriv hm hd s₀).aestronglyMeasurable ?_ (hbi.const_mul 4)
    (ae_of_all _ fun y s _ => (hd y s).hasDerivAt)
  · exact this.2.differentiableAt.differentiableWithinAt
  · refine hb.mono fun y hy s hs => ?_
    have hs' : ‖s - s₀‖ < 1 / 4 := by simpa [dist_eq_norm] using hs
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := s) (R := 1 / 4) (C := bd y) (f := fun s => f s y)
      (by norm_num) (hd y).diffContOnCl (fun z hz => hy z ?_)
    · calc _ ≤ bd y / (1 / 4) := this
        _ = 4 * bd y := by ring
    · have hz' : ‖z - s‖ = 1 / 4 := by simpa [dist_eq_norm] using hz
      have e : z - c = (z - s) + (s - s₀) + (s₀ - c) := by ring
      rw [e]
      linarith [norm_add₃_le (a := z - s) (b := s - s₀) (c := s₀ - c)]

theorem rpow_between {D a b σ : ℝ} (hD : 0 < D) (h1 : a ≤ σ) (h2 : σ ≤ b) : D ^ σ ≤ D ^ a + D ^ b := by
  have ha : 0 < D ^ a := Real.rpow_pos_of_pos hD _
  have hb : 0 < D ^ b := Real.rpow_pos_of_pos hD _
  rcases le_total 1 D with h | h
  · linarith [Real.rpow_le_rpow_of_exponent_le h h2]
  · linarith [Real.rpow_le_rpow_of_exponent_ge hD h h1]

theorem lintegral_add_lt_top {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {f g : Y → ℝ≥0∞} (hf : Measurable f)
    (h1 : ∫⁻ y, f y ∂ν < ∞) (h2 : ∫⁻ y, g y ∂ν < ∞) : ∫⁻ y, f y + g y ∂ν < ∞ := by
  rw [lintegral_add_left hf]; exact ENNReal.add_lt_top.2 ⟨h1, h2⟩

theorem ofReal_split {k p q h : ℝ} (hk : 0 ≤ k) (hp : 0 ≤ p) (hq : 0 ≤ q) (hh : 0 ≤ h) :
    ENNReal.ofReal (k * (p + q) * h) = ENNReal.ofReal (k * p * h) + ENNReal.ofReal (k * q * h) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

theorem auxiliary_statement : ∀ c : ℝ, ∃ R : ℝ, ∀ r : ℕ, ∃ η₀ : ℝ, ∀ η ≥ η₀, ∀ x ρ' : ℝ, 0 ≤ ρ' → ρ' ≤ c * (1 + η) → ∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) (κ : Y → ℂ) (D H : Y → ℝ)
  (I : Y → ℂ → ℂ) (B : ℝ → Y → ℝ≥0∞) (C : ℝ), Measurable κ → Measurable D → Measurable H → (∀ σ, Measurable (B σ)) →
  (∀ s, Measurable (I · s)) → (∀ y, 0 < D y ∧ 1 ≤ H y ∧ Differentiable ℂ (I y) ∧ (∀ s : ℂ, ‖s - (x + 1)‖ ≤ R → ‖I y s‖ ≤ C * H y ^ r) ∧
    ∀ s : ℂ, ‖s - (x + 1)‖ ≤ 1 / 2 → ‖I y s‖ₑ ≤ B (x + 1 / 2) y + B (x + 3 / 2) y) →
  (∀ σ σ' : ℝ, x < σ → σ ≤ x + η → |σ' - x| ≤ η → ∫⁻ y, ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * B σ y ∂ν < ∞ ∧
    Integrable (fun y => ‖κ y‖ * D y ^ σ' * H y ^ (-ρ')) ν) →
  DifferentiableOn ℂ (fun s => ∫ y, κ y * (D y : ℂ) ^ s * I y s ∂ν) (Metric.ball (x + 1 : ℂ) 2) ∧
    ∀ s ∈ Metric.ball (x + 1 : ℂ) 2, Integrable (fun y => κ y * (D y : ℂ) ^ s * I y s) ν := by
  intro c
  set c' := |c| + 1 with hc'def
  have hc' : 1 ≤ c' := by have := abs_nonneg c; linarith
  set R : ℝ := (5 : ℝ) ^ (1 + 2 * c') / 2 with hRdef
  have h2R : 2 * R = (5 : ℝ) ^ (1 + 2 * c') := by rw [hRdef]; ring
  have hL5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlog : Real.log (2 * R) = (1 + 2 * c') * Real.log 5 := by
    rw [h2R, Real.log_rpow (by norm_num)]
  have h125 : (125 : ℝ) ≤ 2 * R := by
    rw [h2R]
    calc (125 : ℝ) = (5 : ℝ) ^ (3 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hR : 5 / 2 < R := by linarith
  set θ := Real.log 5 / Real.log (2 * R) with hθdef
  have hθ : θ = 1 / (1 + 2 * c') := by
    rw [hθdef, hlog]; field_simp
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one (by positivity)]; linarith
  refine ⟨R, fun r => ⟨r / c' + 4, fun η hη x ρ' hρ0 hρ Y _ ν κ D H I B C hκ hD hH hB hI hy hint => ?_⟩⟩
  have hc0 : 0 < c' := by linarith
  have hη4 : 4 ≤ η := by
    have : 0 ≤ (r : ℝ) / c' := by positivity
    linarith
  have hρc : ρ' ≤ c' * (1 + η) := by
    refine hρ.trans ?_
    have : c ≤ c' := by have := le_abs_self c; linarith
    gcongr
  set e := ((r : ℝ) + ρ') * θ / (1 - θ) with hedef
  have he : e ≤ η := by
    have h1 : e = ((r : ℝ) + ρ') / (2 * c') := by
      rw [hedef, hθ]; field_simp; ring
    rw [h1, div_le_iff₀ (by positivity)]
    have h2 : (r : ℝ) / c' * c' = r := by field_simp
    have h3 : ((r : ℝ) / c' + 4) * c' ≤ η * c' := by gcongr
    nlinarith
  set a := x - 3 / 2 with ha
  set b := x + 7 / 2 with hb
  set B₁ := B (x + 1 / 2) with hB₁
  set B₂ := B (x + 3 / 2) with hB₂
  let P : Y → ℝ := fun y => D y ^ a + D y ^ b
  let E : Y → ℝ≥0∞ := fun y => ENNReal.ofReal (‖κ y‖ * P y * H y ^ η) * (B₁ y + B₂ y) +
    ENNReal.ofReal (‖κ y‖ * P y * H y ^ (-ρ'))
  have hmB₁ : Measurable B₁ := hB _
  have hmB₂ : Measurable B₂ := hB _
  have hEm : Measurable E := by
    simp only [E, P]
    fun_prop
  have hia : |a - x| ≤ η := by rw [ha]; rw [show x - 3 / 2 - x = -(3 / 2) by ring, abs_neg, abs_of_pos (by norm_num)]; linarith
  have hib : |b - x| ≤ η := by rw [hb]; rw [show x + 7 / 2 - x = (7 / 2) by ring, abs_of_pos (by norm_num)]; linarith
  have hx1 : x < x + 1 / 2 := by linarith
  have hx2 : x < x + 3 / 2 := by linarith
  have hx3 : x + 1 / 2 ≤ x + η := by linarith
  have hx4 : x + 3 / 2 ≤ x + η := by linarith
  have hU : ∀ σ', |σ' - x| ≤ η → ∫⁻ y, ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * (B₁ y + B₂ y) ∂ν < ∞ := by
    intro σ' hσ
    simp_rw [mul_add]
    exact lintegral_add_lt_top (by fun_prop) (hint _ σ' hx1 hx3 hσ).1 (hint _ σ' hx2 hx4 hσ).1
  have hV : ∀ σ', |σ' - x| ≤ η → ∫⁻ y, ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ (-ρ')) ∂ν < ∞ := fun σ' hσ =>
    (hint _ σ' hx1 hx3 hσ).2.lintegral_lt_top
  have hDa : ∀ (y : Y) (σ : ℝ), 0 ≤ D y ^ σ := fun y σ => Real.rpow_nonneg (hy y).1.le _
  have hHa : ∀ (y : Y) (σ : ℝ), 0 ≤ H y ^ σ := fun y σ => Real.rpow_nonneg (by linarith [(hy y).2.1]) _
  have hEeq : ∀ y, E y = (ENNReal.ofReal (‖κ y‖ * D y ^ a * H y ^ η) * (B₁ y + B₂ y) +
      ENNReal.ofReal (‖κ y‖ * D y ^ b * H y ^ η) * (B₁ y + B₂ y)) +
      (ENNReal.ofReal (‖κ y‖ * D y ^ a * H y ^ (-ρ')) + ENNReal.ofReal (‖κ y‖ * D y ^ b * H y ^ (-ρ'))) := by
    intro y
    simp only [E, P]
    rw [ofReal_split (norm_nonneg _) (hDa y a) (hDa y b) (hHa y _),
      ofReal_split (norm_nonneg _) (hDa y a) (hDa y b) (hHa y _), add_mul]
  have hfin : ∫⁻ y, E y ∂ν < ∞ := by
    simp_rw [hEeq]
    exact lintegral_add_lt_top (by fun_prop) (lintegral_add_lt_top (by fun_prop) (hU a hia) (hU b hib)) (lintegral_add_lt_top (by fun_prop) (hV a hia) (hV b hib))
  set C' := |C| + 1 with hC'def
  have hC1 : 1 ≤ C' := by have := abs_nonneg C; linarith
  have hC0 : 0 < C' := by linarith
  have hpt : ∀ y, E y ≠ ∞ → ∀ s : ℂ, ‖s - (x + 1)‖ ≤ 5 / 2 → ‖κ y * (D y : ℂ) ^ s * I y s‖ ≤ C' * (E y).toReal := by
    intro y hyE s hs
    obtain ⟨hD0, hH1, hId, hbR, hb2⟩ := hy y
    have hH0 : 0 < H y := by linarith
    by_cases hk : κ y = 0
    · simp only [hk, zero_mul, norm_zero]; positivity
    have hk' : 0 < ‖κ y‖ := norm_pos_iff.2 hk
    have hP : 0 < P y := add_pos (Real.rpow_pos_of_pos hD0 _) (Real.rpow_pos_of_pos hD0 _)
    have hHη : 0 < H y ^ η := Real.rpow_pos_of_pos hH0 _
    have hw : 0 < ‖κ y‖ * P y * H y ^ η := by positivity
    have hBf : B₁ y + B₂ y ≠ ∞ := by
      intro h
      apply hyE
      simp only [E, h]
      rw [ENNReal.mul_top (by simpa using hw)]; simp
    set bb := (B₁ y + B₂ y).toReal with hbb
    have hbb0 : 0 ≤ bb := ENNReal.toReal_nonneg
    have hbI : ∀ z : ℂ, ‖z - (x + 1)‖ ≤ 1 / 2 → ‖I y z‖ ≤ bb := by
      intro z hz
      have := ENNReal.toReal_mono hBf (hb2 z hz)
      simpa using this
    have hHr : 0 < H y ^ r := by positivity
    have hK : ∀ z : ℂ, ‖z - (x + 1)‖ ≤ R → ‖I y z‖ ≤ C' * H y ^ r := by
      intro z hz
      refine (hbR z hz).trans ?_
      have : C ≤ C' := by have := le_abs_self C; linarith
      gcongr
    have h1 := tcB hId hR (by positivity) hbb0 hK hbI hs
    have h2 : (C' * H y ^ r) ^ θ ≤ C' * H y ^ ((r : ℝ) * θ) := by
      rw [Real.mul_rpow hC0.le hHr.le, ← Real.rpow_natCast, ← Real.rpow_mul hH0.le]
      gcongr
      calc C' ^ θ ≤ C' ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC1 hθ1.le
        _ = C' := Real.rpow_one _
    have h3 := young hbb0 hH1 hθ0 hθ1 (Nat.cast_nonneg r) hρ0
    have h4 : H y ^ e ≤ H y ^ η := Real.rpow_le_rpow_of_exponent_le hH1 he
    have h5 : ‖I y s‖ ≤ C' * (bb * H y ^ η + H y ^ (-ρ')) := by
      calc ‖I y s‖ ≤ bb ^ (1 - θ) * (C' * H y ^ r) ^ θ := h1
        _ ≤ bb ^ (1 - θ) * (C' * H y ^ ((r : ℝ) * θ)) := by gcongr
        _ = C' * (bb ^ (1 - θ) * H y ^ ((r : ℝ) * θ)) := by ring
        _ ≤ C' * (bb * H y ^ e + H y ^ (-ρ')) := by gcongr
        _ ≤ _ := by gcongr
    have hre : |s.re - (x + 1)| ≤ 5 / 2 := by
      have := Complex.abs_re_le_norm (s - (x + 1))
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re] at this
      linarith
    have hre' := abs_le.1 hre
    have h6 : ‖(D y : ℂ) ^ s‖ ≤ P y := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hD0]
      exact rpow_between hD0 (by rw [ha]; linarith [hre'.1]) (by rw [hb]; linarith [hre'.2])
    have h7 : (E y).toReal = ‖κ y‖ * P y * H y ^ η * bb + ‖κ y‖ * P y * H y ^ (-ρ') := by
      have hHρ : 0 ≤ H y ^ (-ρ') := hHa y _
      simp only [E]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBf) ENNReal.ofReal_ne_top,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hw.le, ENNReal.toReal_ofReal (by positivity)]
    rw [h7, norm_mul, norm_mul]
    calc ‖κ y‖ * ‖(D y : ℂ) ^ s‖ * ‖I y s‖ ≤ ‖κ y‖ * P y * (C' * (bb * H y ^ η + H y ^ (-ρ'))) := by gcongr
      _ = _ := by ring
  have hae : ∀ᵐ y ∂ν, E y ≠ ∞ := (ae_lt_top hEm hfin.ne).mono fun y h => h.ne
  have hbi : Integrable (fun y => C' * (E y).toReal) ν :=
    (integrable_toReal_of_lintegral_ne_top hEm.aemeasurable hfin.ne).const_mul _
  refine dom_diff (f := fun s y => κ y * (D y : ℂ) ^ s * I y s) (c := (x + 1 : ℂ)) (fun s => ?_) (fun y => ?_) hbi
    (hae.mono fun y h s hs => hpt y h s hs)
  · exact (hκ.mul ((Complex.measurable_ofReal.comp hD).pow_const s)).mul (hI s)
  · have hDne : (D y : ℂ) ≠ 0 := by exact_mod_cast (hy y).1.ne'
    exact ((differentiable_const _).mul ((differentiable_id).const_cpow (Or.inl hDne))).mul (hy y).2.2.1

end CyclicBaseChange.I.ThreeCirclesHartogs
end
end
section
open Metric Set Filter Topology Complex MeasureTheory MeromorphicOn
open scoped ENNReal
noncomputable section
namespace CyclicBaseChange.I.ThreeCirclesHartogs

def lp (x : ℝ) : ℝ := Real.log (max x 1)

theorem lp_nonneg (x : ℝ) : 0 ≤ lp x := Real.log_nonneg (le_max_right _ _)

theorem lp_cont {h : ℂ → ℂ} {s : Set ℂ} (hc : ContinuousOn h s) : ContinuousOn (fun w => lp ‖h w‖) s :=
  ContinuousOn.log (hc.norm.sup continuousOn_const) fun _ _ => (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'

theorem logPlus_norm_le_circleAverage {h : ℂ → ℂ} {z : ℂ} {t : ℝ} (ht : 0 < t) (hA : AnalyticOnNhd ℂ h (closedBall z t)) :
    lp ‖h z‖ ≤ Real.circleAverage (fun w => lp ‖h w‖) z t := by
  have hc : ContinuousOn h (closedBall z t) := hA.continuousOn
  have hci : CircleIntegrable (fun w => lp ‖h w‖) z t :=
    ((lp_cont hc).mono sphere_subset_closedBall).circleIntegrable ht.le
  by_cases h1 : ‖h z‖ ≤ 1
  · have : lp ‖h z‖ = 0 := by simp [lp, max_eq_right h1]
    rw [this]
    exact Real.circleAverage_nonneg_of_nonneg (fun w _ => lp_nonneg _)
  · push Not at h1
    have hne : h z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h1; linarith
    have habs : |t| = t := abs_of_pos ht
    have hA' : AnalyticOnNhd ℂ h (closedBall z |t|) := by rwa [habs]
    have hJ := AnalyticOnNhd.circleAverage_log_norm (c := z) (R := t) ht.ne' hA' hne
    have hfs : 0 ≤ ∑ᶠ u, (divisor h (closedBall z |t|) u : ℝ) * Real.log (t * ‖z - u‖⁻¹) := by
      refine finsum_nonneg fun u => ?_
      by_cases hu : u ∈ closedBall z |t|
      · refine mul_nonneg (by exact_mod_cast hA'.divisor_nonneg u) ?_
        by_cases huz : u = z
        · simp [huz]
        · refine Real.log_nonneg ?_
          have h2 : 0 < ‖z - u‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm huz))
          have h3 : ‖z - u‖ ≤ t := by
            rw [habs] at hu
            simpa [dist_eq_norm, norm_sub_rev] using hu
          rw [← div_eq_mul_inv, one_le_div h2]
          exact h3
      · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
    have hint : CircleIntegrable (fun w => Real.log ‖h w‖) z t :=
      MeromorphicOn.circleIntegrable_log_norm (fun w hw => (hA' w (sphere_subset_closedBall hw)).meromorphicAt)
    have hm := Real.circleAverage_mono hint hci (fun w _ => ?_)
    · have : lp ‖h z‖ = Real.log ‖h z‖ := by simp [lp, max_eq_left h1.le]
      rw [this]
      linarith
    · by_cases h0 : h w = 0
      · simpa [h0] using lp_nonneg 0
      · exact Real.log_le_log (norm_pos_iff.2 h0) (le_max_left _ _)

def cA (t : ℝ) : ℝ≥0∞ := ∫⁻ u in Ioo 0 t, ENNReal.ofReal u * ENNReal.ofReal (2 * Real.pi)

theorem circ_lint {h : ℂ → ℂ} {z : ℂ} {t : ℝ} (ht : 0 < t) (hA : AnalyticOnNhd ℂ h (closedBall z t)) :
    ENNReal.ofReal (lp ‖h z‖) * ENNReal.ofReal (2 * Real.pi) ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (lp ‖h (circleMap z t θ)‖) := by
  set φ : ℝ → ℝ := fun θ => lp ‖h (circleMap z t θ)‖ with hφ
  have hcm : ∀ θ, circleMap z t θ ∈ closedBall z t := fun θ =>
    sphere_subset_closedBall (by simp [abs_of_pos ht])
  have hφc : Continuous φ :=
    (lp_cont hA.continuousOn).comp_continuous (continuous_circleMap z t) hcm
  have hper : Function.Periodic φ (2 * Real.pi) := fun θ => by
    simp only [hφ, periodic_circleMap z t θ]
  have hpi := Real.pi_pos
  have e1 : ∫ θ in (0 : ℝ)..2 * Real.pi, φ θ = ∫ θ in Ioo (-Real.pi) Real.pi, φ θ := by
    have := hper.intervalIntegral_add_eq 0 (-Real.pi)
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at this
    rw [this, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  have hs := logPlus_norm_le_circleAverage ht hA
  rw [Real.circleAverage_def, e1, smul_eq_mul] at hs
  have hint : Integrable φ (volume.restrict (Ioo (-Real.pi) Real.pi)) :=
    (hφc.integrableOn_Icc (a := -Real.pi) (b := Real.pi)).mono_set Ioo_subset_Icc_self
  rw [← ENNReal.ofReal_mul (lp_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun θ => lp_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : 0 < 2 * Real.pi := by positivity
  have h3 := mul_le_mul_of_nonneg_left hs h2.le
  rw [← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul] at h3
  linarith

theorem area_mean {h : ℂ → ℂ} {z : ℂ} {t₀ : ℝ} (ht : 0 < t₀) (hA : AnalyticOnNhd ℂ h (closedBall z t₀)) :
    ENNReal.ofReal (lp ‖h z‖) * cA t₀ ≤ ∫⁻ w in ball z t₀, ENNReal.ofReal (lp ‖h w‖) := by
  classical
  set F : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal (lp ‖h w‖) with hF
  set g : ℂ → ℝ≥0∞ := (ball z t₀).indicator F with hg
  have hFc : ContinuousOn F (ball z t₀) :=
    ENNReal.continuous_ofReal.comp_continuousOn (lp_cont (hA.continuousOn.mono ball_subset_closedBall))
  have hgm : Measurable g := by
    rw [hg, ← Set.piecewise_eq_indicator]
    exact hFc.measurable_piecewise continuousOn_const measurableSet_ball
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_add_left_eq_self g z,
    ← Complex.lintegral_comp_polarCoord_symm (fun w => g (z + w)), polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
  · have hsub : (Ioo 0 t₀ : Set ℝ) ⊆ Ioi 0 := fun u hu => hu.1
    refine le_trans ?_ (lintegral_mono_set hsub)
    rw [cA, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
    have hA' : AnalyticOnNhd ℂ h (closedBall z u) := hA.mono (closedBall_subset_closedBall hu.2.le)
    have h1 := circ_lint hu.1 hA'
    have h2 : ∀ θ ∈ Ioo (-Real.pi) Real.pi, ENNReal.ofReal u * ENNReal.ofReal (lp ‖h (circleMap z u θ)‖) =
        ENNReal.ofReal u • g (z + Complex.polarCoord.symm (u, θ)) := by
      intro θ _
      have e : z + Complex.polarCoord.symm (u, θ) = circleMap z u θ := by
        rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hm : circleMap z u θ ∈ ball z t₀ := by
        simp only [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hu.1]
        exact hu.2
      rw [e, hg, Set.indicator_of_mem hm]
      rfl
    rw [← setLIntegral_congr_fun measurableSet_Ioo h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ = ENNReal.ofReal u * (ENNReal.ofReal (lp ‖h z‖) * ENNReal.ofReal (2 * Real.pi)) := by ring
      _ ≤ _ := by gcongr
  · refine Measurable.aemeasurable ?_
    have hs : Measurable fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
    exact (ENNReal.measurable_ofReal.comp measurable_fst).smul (hgm.comp (measurable_const.add hs))

end CyclicBaseChange.I.ThreeCirclesHartogs
end
end
section
open Metric Set Filter Topology Complex MeasureTheory
open scoped ENNReal
noncomputable section
namespace CyclicBaseChange.I.ThreeCirclesHartogs

theorem auxConstant_pos {t : ℝ} (ht : 0 < t) : 0 < cA t := by
  have hpi := Real.pi_pos
  set q : ℝ≥0∞ := ENNReal.ofReal (t / 2) * ENNReal.ofReal (2 * Real.pi) with hq
  have hq0 : 0 < q := by
    rw [hq]
    exact ENNReal.mul_pos (by simpa using ht) (by simp [hpi])
  have hv : 0 < volume (Ioo (t / 2) t) := by
    rw [Real.volume_Ioo]; simpa using (by linarith : 0 < t - t / 2)
  calc 0 < q * volume (Ioo (t / 2) t) := ENNReal.mul_pos hq0.ne' hv.ne'
    _ = ∫⁻ _ in Ioo (t / 2) t, q := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ u in Ioo (t / 2) t, ENNReal.ofReal u * ENNReal.ofReal (2 * Real.pi) := by
      refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
      rw [hq]
      gcongr
      exact hu.1.le
    _ ≤ cA t := lintegral_mono_set fun u hu => ⟨by linarith [hu.1], hu.2⟩

theorem unif_small {a : ℕ → ℂ → ℂ} {r M₀ B₀ T : ℝ} (hr : 0 < r) (hd : ∀ n, DifferentiableOn ℂ (a n) (ball 0 r))
    (hM : 1 ≤ M₀) (hB : 1 ≤ B₀) (hb : ∀ n, ∀ τ ∈ ball (0 : ℂ) r, ‖a n τ‖ ≤ M₀ * B₀ ^ n)
    (hs : ∀ τ ∈ ball (0 : ℂ) r, ∀ T : ℝ, 1 ≤ T → ∃ K, ∀ n, ‖a n τ‖ * T ^ n ≤ K) (hT : 1 ≤ T) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ n, ∀ τ : ℂ, ‖τ‖ ≤ r / 8 → ‖a n τ‖ * T ^ n ≤ N := by
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, T₁ = Real.exp 1 * T := ⟨_, rfl⟩
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hT₁1 : 1 ≤ T₁ := by rw [hT₁]; nlinarith
  have hT0 : 0 < T := by linarith
  have hT₁0 : 0 < T₁ := by linarith
  let b : ℕ → ℂ → ℂ := fun n τ => ((T₁ : ℂ) ^ n) * a n τ
  have hbn : ∀ n τ, ‖b n τ‖ = ‖a n τ‖ * T₁ ^ n := by
    intro n τ
    simp only [b, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT₁0]
    ring
  have hbd : ∀ n, DifferentiableOn ℂ (b n) (ball 0 r) := fun n =>
    (differentiableOn_const _).mul (hd n)
  let Fn : ℕ → ℂ → ℝ≥0∞ := fun n τ => ENNReal.ofReal (1 / ((n : ℝ) + 1)) * ENNReal.ofReal (lp ‖b n τ‖)
  set μ := (volume : Measure ℂ).restrict (ball 0 (r / 2)) with hμ
  have hsub : ball (0 : ℂ) (r / 2) ⊆ ball 0 r := ball_subset_ball (by linarith)
  set V := Real.log M₀ + Real.log (B₀ * T₁) with hV
  have hlM : 0 ≤ Real.log M₀ := Real.log_nonneg hM
  have hBT : 1 ≤ B₀ * T₁ := by nlinarith
  have hlB : 0 ≤ Real.log (B₀ * T₁) := Real.log_nonneg hBT
  have hFb : ∀ n, ∀ τ ∈ ball (0 : ℂ) r, Fn n τ ≤ ENNReal.ofReal V := by
    intro n τ hτ
    simp only [Fn]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hQ : ‖b n τ‖ ≤ M₀ * (B₀ * T₁) ^ n := by
      rw [hbn, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb n τ hτ) (by positivity)
    have hQ1 : 1 ≤ M₀ * (B₀ * T₁) ^ n := by
      have : 1 ≤ (B₀ * T₁) ^ n := one_le_pow₀ hBT
      nlinarith
    have hl : lp ‖b n τ‖ ≤ Real.log M₀ + n * Real.log (B₀ * T₁) := by
      have : lp ‖b n τ‖ ≤ Real.log (M₀ * (B₀ * T₁) ^ n) :=
        Real.log_le_log (by positivity) (max_le hQ hQ1)
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hn1]
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have hlim : Tendsto (fun n => ∫⁻ τ, Fn n τ ∂μ) atTop (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => ENNReal.ofReal V) (fun n => ?_) (fun n => ?_) ?_ ?_
    · have hc : ContinuousOn (Fn n) (ball 0 (r / 2)) := by
        have h1 : ContinuousOn (fun τ => ENNReal.ofReal (lp ‖b n τ‖)) (ball 0 (r / 2)) :=
          ENNReal.continuous_ofReal.comp_continuousOn (lp_cont ((hbd n).continuousOn.mono hsub))
        have h2 : ContinuousOn (fun τ => ENNReal.ofReal (1 / ((n : ℝ) + 1) * lp ‖b n τ‖)) (ball 0 (r / 2)) :=
          ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (lp_cont ((hbd n).continuousOn.mono hsub)))
        refine h2.congr fun τ _ => ?_
        simp only [Fn]
        rw [← ENNReal.ofReal_mul (by positivity)]
      exact hc.aemeasurable measurableSet_ball
    · exact ae_restrict_of_forall_mem measurableSet_ball fun τ hτ => hFb n τ (hsub hτ)
    · simp only [lintegral_const, hμ, Measure.restrict_apply, MeasurableSet.univ, univ_inter]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
    · refine ae_restrict_of_forall_mem measurableSet_ball fun τ hτ => ?_
      obtain ⟨K, hK⟩ := hs τ (hsub hτ) T₁ hT₁1
      set K₁ := lp K with hK₁
      have h1 : ∀ n, Fn n τ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1) * K₁) := by
        intro n
        simp only [Fn]
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : lp ‖b n τ‖ ≤ K₁ := by
          refine Real.log_le_log (by positivity) (max_le_max_right 1 ?_)
          rw [hbn]; exact hK n
        gcongr
      have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1) * K₁)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const K₁
        rw [zero_mul] at this
        simpa using ENNReal.tendsto_ofReal this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => by simp) h1
  simp only [lintegral_zero] at hlim
  have hc0 := auxConstant_pos (t := r / 4) (by positivity)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlim.eventually_lt_const hc0)
  have hfar : ∀ n ≥ n₀, ∀ τ : ℂ, ‖τ‖ ≤ r / 8 → ‖a n τ‖ * T ^ n ≤ Real.exp 1 := by
    intro n hn z hz
    have hcl : closedBall z (r / 4) ⊆ ball 0 r := by
      intro w hw
      have h1 : ‖w - z‖ ≤ r / 4 := by simpa [dist_eq_norm] using hw
      have h2 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
      simp only [mem_ball, dist_zero_right]
      linarith
    have hbl : ball z (r / 4) ⊆ ball 0 (r / 2) := by
      intro w hw
      have h1 : ‖w - z‖ < r / 4 := by simpa [dist_eq_norm] using hw
      have h2 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
      simp only [mem_ball, dist_zero_right]
      linarith
    have hA : AnalyticOnNhd ℂ (b n) (closedBall z (r / 4)) :=
      ((hbd n).analyticOnNhd isOpen_ball).mono hcl
    have h3 := area_mean (by positivity) hA
    have h4 : Fn n z * cA (r / 4) < cA (r / 4) := by
      calc Fn n z * cA (r / 4) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) * (ENNReal.ofReal (lp ‖b n z‖) * cA (r / 4)) := by
            simp only [Fn]; ring
        _ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) * ∫⁻ w in ball z (r / 4), ENNReal.ofReal (lp ‖b n w‖) := by gcongr
        _ = ∫⁻ w in ball z (r / 4), Fn n w := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ∫⁻ w, Fn n w ∂μ := lintegral_mono_set hbl
        _ < _ := hn₀ n hn
    have h5 : Fn n z < 1 := by
      by_contra hcon
      push Not at hcon
      have : cA (r / 4) ≤ Fn n z * cA (r / 4) := by
        calc cA (r / 4) = 1 * cA (r / 4) := (one_mul _).symm
          _ ≤ _ := by gcongr
      exact absurd h4 (not_lt.2 this)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h6 : lp ‖b n z‖ < (n : ℝ) + 1 := by
      simp only [Fn] at h5
      rw [← ENNReal.ofReal_mul (by positivity)] at h5
      have h7 : 1 / ((n : ℝ) + 1) * lp ‖b n z‖ < 1 := by
        have := (ENNReal.ofReal_lt_one).1 h5
        exact this
      rw [div_mul_eq_mul_div, one_mul, div_lt_one hn1] at h7
      exact h7
    have h8 : ‖b n z‖ ≤ Real.exp ((n : ℝ) + 1) := by
      have h9 : max ‖b n z‖ 1 < Real.exp ((n : ℝ) + 1) :=
        (Real.log_lt_iff_lt_exp (by positivity)).1 h6
      exact (le_max_left _ _).trans h9.le
    rw [hbn, hT₁, mul_pow, Real.exp_one_pow, Real.exp_add] at h8
    have hen : 0 < Real.exp (n : ℝ) := Real.exp_pos _
    have : Real.exp (n : ℝ) * (‖a n z‖ * T ^ n) ≤ Real.exp (n : ℝ) * Real.exp 1 := by
      calc _ = ‖a n z‖ * (Real.exp (n : ℝ) * T ^ n) := by ring
        _ ≤ _ := h8
    exact le_of_mul_le_mul_left this hen
  set Sg := ∑ n ∈ Finset.range n₀, M₀ * B₀ ^ n * T ^ n with hSg
  have hterm : ∀ n, 0 ≤ M₀ * B₀ ^ n * T ^ n := fun n => by positivity
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun n _ => hterm n
  refine ⟨Real.exp 1 + Sg, by linarith, fun n τ hτ => ?_⟩
  rcases lt_or_ge n n₀ with hn | hn
  · have hτr : τ ∈ ball (0 : ℂ) r := by
      simp only [mem_ball, dist_zero_right]; linarith
    have h1 : ‖a n τ‖ * T ^ n ≤ M₀ * B₀ ^ n * T ^ n := by
      have := hb n τ hτr
      gcongr
    have h2 : M₀ * B₀ ^ n * T ^ n ≤ Sg :=
      Finset.single_le_sum (f := fun n => M₀ * B₀ ^ n * T ^ n) (fun n _ => hterm n) (Finset.mem_range.2 hn)
    linarith [Real.exp_pos 1]
  · linarith [hfar n hn τ hτ]

end CyclicBaseChange.I.ThreeCirclesHartogs
end
end
section
open Metric Set Filter Topology Complex MeasureTheory
noncomputable section
namespace CyclicBaseChange.I.ThreeCirclesHartogs

theorem tcG {f : ℂ → ℂ} {r₁ r' r₂ K b : ℝ} (h1 : 0 < r₁) (h2 : r₁ < r') (h3 : r' < r₂)
    (hf : DiffContOnCl ℂ f (ball 0 r₂)) (hK : 0 < K) (hb : 0 ≤ b)
    (hKb : ∀ z : ℂ, ‖z‖ ≤ r₂ → ‖f z‖ ≤ K) (hbb : ∀ z : ℂ, ‖z‖ ≤ r₁ → ‖f z‖ ≤ b) {z : ℂ} (hz : ‖z‖ ≤ r') :
    ‖f z‖ ≤ b ^ (1 - Real.log (r' / r₁) / Real.log (r₂ / r₁)) * K ^ (Real.log (r' / r₁) / Real.log (r₂ / r₁)) := by
  set θ := Real.log (r' / r₁) / Real.log (r₂ / r₁) with hθ
  have hq1 : 1 < r' / r₁ := (one_lt_div h1).2 h2
  have hq2 : r' / r₁ < r₂ / r₁ := by gcongr
  have hL1 : 0 < Real.log (r' / r₁) := Real.log_pos hq1
  have hL2 : Real.log (r' / r₁) < Real.log (r₂ / r₁) := Real.log_lt_log (by linarith) hq2
  have hL3 : 0 < Real.log (r₂ / r₁) := hL1.trans hL2
  have hθ1 : θ < 1 := (div_lt_one hL3).2 hL2
  have hθ0 : 0 < θ := div_pos hL1 hL3
  set A := min b K with hA
  have hA0 : 0 ≤ A := le_min hb hK.le
  have hAK : A ≤ K := min_le_right _ _
  have hAb : A ≤ b := min_le_left _ _
  have hin : ∀ z : ℂ, ‖z‖ ≤ r₁ → ‖f z‖ ≤ A := fun z hz =>
    le_min (hbb z hz) (hKb z (by linarith))
  have hfin : A ^ (1 - θ) * K ^ θ ≤ b ^ (1 - θ) * K ^ θ := by
    gcongr
  refine le_trans ?_ hfin
  by_cases hz2 : ‖z‖ ≤ r₁
  · have h3 : A ^ θ ≤ K ^ θ := Real.rpow_le_rpow hA0 hAK hθ0.le
    calc ‖f z‖ ≤ A := hin z hz2
      _ = A ^ (1 - θ) * A ^ θ := by
        rw [← Real.rpow_add' hA0 (by simp)]; simp
      _ ≤ _ := by gcongr
  · push Not at hz2
    have key := tc3 (h := f) (c := 0) (z := z) (r₁ := r₁) (r₂ := r₂) (A := A) (B := K) h1 (h2.trans h3)
      hf (fun w hw => hin w (by simpa using hw.le))
      (fun w hw => hKb w (by simpa using hw.le)) (by simpa using hz2.le) (by simpa using (by linarith : ‖z‖ ≤ r₂))
    simp only [sub_zero] at key
    set t := Real.log (‖z‖ / r₁) / Real.log (r₂ / r₁) with ht
    have htθ : t ≤ θ := by
      rw [ht, hθ]
      refine div_le_div_of_nonneg_right (Real.log_le_log (div_pos (by linarith) h1) (by gcongr)) hL3.le
    have ht0 : 0 ≤ t := by
      rw [ht]
      refine div_nonneg (Real.log_nonneg ?_) hL3.le
      rw [le_div_iff₀ h1]; linarith
    refine key.trans ?_
    have e1 : A ^ (1 - t) = A ^ (1 - θ) * A ^ (θ - t) := by
      rw [← Real.rpow_add' hA0 (by linarith)]; congr 1; ring
    have e2 : K ^ θ = K ^ (θ - t) * K ^ t := by
      rw [← Real.rpow_add hK]; congr 1; ring
    rw [e1, e2]
    have h4 : A ^ (θ - t) ≤ K ^ (θ - t) := Real.rpow_le_rpow hA0 hAK (by linarith)
    calc A ^ (1 - θ) * A ^ (θ - t) * K ^ t ≤ A ^ (1 - θ) * K ^ (θ - t) * K ^ t := by gcongr
      _ = _ := by ring

theorem hartogs {a : ℕ → ℂ → ℂ} {R r M₀ B₀ R' S : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hd : ∀ n, DifferentiableOn ℂ (a n) (ball 0 R)) (hM : 1 ≤ M₀) (hB : 1 ≤ B₀)
    (hb : ∀ n, ∀ τ ∈ ball (0 : ℂ) R, ‖a n τ‖ ≤ M₀ * B₀ ^ n)
    (hs : ∀ τ ∈ ball (0 : ℂ) r, ∀ T : ℝ, 1 ≤ T → ∃ K, ∀ n, ‖a n τ‖ * T ^ n ≤ K)
    (hR' : R' < R) (hS : 1 ≤ S) : ∃ N : ℝ, ∀ n, ∀ τ : ℂ, ‖τ‖ ≤ R' → ‖a n τ‖ * S ^ n ≤ N := by
  have hrb : ball (0 : ℂ) r ⊆ ball 0 R := ball_subset_ball hrR
  set R₁ := max R' (r / 2) with hR₁
  have hR₁R : R₁ < R := max_lt hR' (by linarith)
  set R₂ := (R₁ + R) / 2 with hR₂
  have h12 : R₁ < R₂ := by rw [hR₂]; linarith
  have h2R : R₂ < R := by rw [hR₂]; linarith
  have hδ : r / 8 < R₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  set θ := Real.log (R₁ / (r / 8)) / Real.log (R₂ / (r / 8)) with hθ
  have hr8 : 0 < r / 8 := by positivity
  have hq1 : 1 < R₁ / (r / 8) := (one_lt_div hr8).2 hδ
  have hq2 : R₁ / (r / 8) < R₂ / (r / 8) := by gcongr
  have hL1 : 0 < Real.log (R₁ / (r / 8)) := Real.log_pos hq1
  have hL2 : Real.log (R₁ / (r / 8)) < Real.log (R₂ / (r / 8)) := Real.log_lt_log (by linarith) hq2
  have hL3 : 0 < Real.log (R₂ / (r / 8)) := hL1.trans hL2
  have hθ1 : θ < 1 := (div_lt_one hL3).2 hL2
  have hθ0 : 0 < θ := div_pos hL1 hL3
  have h1θ : 0 < 1 - θ := by linarith
  have hSB : 1 ≤ S * B₀ := by nlinarith
  have hSB0 : 0 < S * B₀ := by linarith
  set T := (S * B₀) ^ (1 / (1 - θ)) with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow hSB (by positivity)
  have hT0 : 0 < T := by linarith
  have hTe : T ^ (1 - θ) = S * B₀ := by
    rw [hT, ← Real.rpow_mul hSB0.le, one_div_mul_cancel h1θ.ne', Real.rpow_one]
  obtain ⟨N, hN1, hN⟩ := unif_small (a := a) (r := r) (M₀ := M₀) (B₀ := B₀) hr (fun n => (hd n).mono hrb) hM hB
    (fun n τ hτ => hb n τ (hrb hτ)) hs hT1
  refine ⟨N * M₀, fun n τ hτ => ?_⟩
  have hM0 : 0 < M₀ := by linarith
  have hB0 : 0 < B₀ := by linarith
  have hS0 : 0 < S := by linarith
  have hN0 : 0 < N := by linarith
  have hcl : closedBall (0 : ℂ) R₂ ⊆ ball 0 R := closedBall_subset_ball h2R
  have hτ1 : ‖τ‖ ≤ R₁ := hτ.trans (le_max_left _ _)
  have key := tcG (f := a n) (K := M₀ * B₀ ^ n) (b := N * (T⁻¹) ^ n) hr8 hδ h12
    (((hd n).mono hcl).diffContOnCl_ball subset_rfl) (by positivity) (by positivity)
    (fun z hz => hb n z (hcl (by simpa using hz)))
    (fun z hz => by
      have := hN n z hz
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact this) hτ1
  have e1 : (N * (T⁻¹) ^ n) ^ (1 - θ) ≤ N * ((S * B₀)⁻¹) ^ n := by
    rw [Real.mul_rpow hN0.le (by positivity), ← Real.rpow_pow_comm (by positivity), Real.inv_rpow hT0.le, hTe]
    have : N ^ (1 - θ) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    rw [Real.rpow_one] at this
    gcongr
  have e2 : (M₀ * B₀ ^ n) ^ θ ≤ M₀ * B₀ ^ n := by
    have h1 : 1 ≤ M₀ * B₀ ^ n := by
      have : 1 ≤ B₀ ^ n := one_le_pow₀ hB
      nlinarith
    calc (M₀ * B₀ ^ n) ^ θ ≤ (M₀ * B₀ ^ n) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hθ1.le
      _ = _ := Real.rpow_one _
  calc ‖a n τ‖ * S ^ n ≤ (N * ((S * B₀)⁻¹) ^ n) * (M₀ * B₀ ^ n) * S ^ n := by
        have : ‖a n τ‖ ≤ (N * ((S * B₀)⁻¹) ^ n) * (M₀ * B₀ ^ n) :=
          key.trans (mul_le_mul e1 e2 (by positivity) (by positivity))
        gcongr
    _ = N * M₀ := by
        rw [inv_pow, mul_pow]
        field_simp

end CyclicBaseChange.I.ThreeCirclesHartogs
end
end
section
open Metric Set Filter Topology Complex MeasureTheory
open scoped NNReal
noncomputable section
namespace CyclicBaseChange.I.ThreeCirclesHartogs

theorem meas_deriv' {Y : Type} [MeasurableSpace Y] {f : ℂ → Y → ℂ} {s₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hm : ∀ s ∈ ball s₀ δ, Measurable (f s)) (hd : ∀ y, DifferentiableAt ℂ (fun s => f s y) s₀) :
    Measurable (fun y => deriv (fun s => f s y) s₀) := by
  let u : ℕ → ℂ := fun n => s₀ + ((δ / 2 : ℝ) : ℂ) * ((n : ℂ) + 1)⁻¹
  have hne : ∀ n : ℕ, ((n : ℂ) + 1) ≠ 0 := fun n => by exact_mod_cast Nat.succ_ne_zero n
  have hu : Tendsto u atTop (𝓝[≠] s₀) := by
    have h0 : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
      simpa [one_div] using this
    have h1 : Tendsto u atTop (𝓝 s₀) := by
      simpa [u] using tendsto_const_nhds.add (h0.const_mul ((δ / 2 : ℝ) : ℂ))
    refine tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n => ?_⟩
    have h2 : ((δ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : δ / 2 ≠ 0)
    have : ((δ / 2 : ℝ) : ℂ) * ((n : ℂ) + 1)⁻¹ ≠ 0 := mul_ne_zero h2 (inv_ne_zero (hne n))
    simpa [u] using this
  have hub : ∀ n, u n ∈ ball s₀ δ := by
    intro n
    simp only [mem_ball, dist_eq_norm, u, add_sub_cancel_left, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have h1 : (1 : ℝ) ≤ ‖(n : ℂ) + 1‖ := by
      have : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos n
    have h2 : ‖(n : ℂ) + 1‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    rw [abs_of_pos (by positivity)]
    nlinarith
  refine measurable_of_tendsto_metrizable (f := fun n y => slope (fun s => f s y) s₀ (u n)) (fun n => ?_) ?_
  · simp only [slope, vsub_eq_sub, smul_eq_mul]
    exact ((hm _ (hub n)).sub (hm _ (mem_ball_self hδ))).const_mul _
  · rw [tendsto_pi_nhds]
    intro y
    exact ((hd y).hasDerivAt.tendsto_slope).comp hu

theorem par_diff {G : ℂ → ℝ → ℂ} {U : Set ℂ} {K b : ℝ} (hU : IsOpen U) (hc : ∀ τ ∈ U, Continuous (G τ))
    (hd : ∀ θ, DifferentiableOn ℂ (fun τ => G τ θ) U) (hb : ∀ τ ∈ U, ∀ θ, ‖G τ θ‖ ≤ K) :
    DifferentiableOn ℂ (fun τ => ∫ θ in (0 : ℝ)..b, G τ θ) U := by
  intro τ₀ hτ₀
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU τ₀ hτ₀
  set δ := ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hin : ∀ τ ∈ ball τ₀ δ, closedBall τ δ ⊆ U := by
    intro τ hτ w hw
    apply hεU
    have h1 : dist w τ ≤ δ := hw
    have h2 : dist τ τ₀ < δ := hτ
    have := dist_triangle w τ τ₀
    simp only [mem_ball]
    linarith
  have hsub : ball τ₀ δ ⊆ U := fun τ hτ => hin τ hτ (mem_closedBall_self hδ0.le)
  have hat : ∀ θ, ∀ τ ∈ ball τ₀ δ, DifferentiableAt ℂ (fun τ => G τ θ) τ := fun θ τ hτ =>
    (hd θ τ (hsub hτ)).differentiableAt (hU.mem_nhds (hsub hτ))
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℂ) (F := G)
    (F' := fun τ θ => deriv (fun τ => G τ θ) τ) (x₀ := τ₀) (s := ball τ₀ δ) (a := 0) (b := b) (bound := fun _ => K / δ)
    (ball_mem_nhds _ hδ0)
    (by filter_upwards [ball_mem_nhds τ₀ hδ0] with τ hτ using (hc τ (hsub hτ)).aestronglyMeasurable)
    ((hc τ₀ hτ₀).intervalIntegrable _ _)
    (meas_deriv' hδ0 (fun s hs => (hc s (hsub hs)).measurable) (fun y => hat y τ₀ (mem_ball_self hδ0))).aestronglyMeasurable
    (ae_of_all _ fun θ _ τ hτ => ?_) intervalIntegrable_const
    (ae_of_all _ fun θ _ τ hτ => (hat θ τ hτ).hasDerivAt)
  · exact this.2.differentiableAt.differentiableWithinAt
  · exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ0
      (((hd θ).mono (hin τ hτ)).diffContOnCl_ball subset_rfl)
      (fun z hz => hb z (hin τ hτ (sphere_subset_closedBall hz)) θ)

def hp : ℝ≥0 := 1 / 2

theorem hp_coe : (hp : ℝ) = 1 / 2 := by simp [hp]

def cf (F : ℂ → ℂ → ℂ) (s₁ : ℂ) (n : ℕ) (τ : ℂ) : ℂ := (cauchyPowerSeries (fun s => F s τ) s₁ (hp : ℝ)).coeff n

def CauchyCoefficientIntegrand (F : ℂ → ℂ → ℂ) (s₁ : ℂ) (n : ℕ) (τ : ℂ) (θ : ℝ) : ℂ :=
  deriv (circleMap s₁ (hp : ℝ)) θ • ((1 / (circleMap s₁ (hp : ℝ) θ - s₁)) ^ n • (circleMap s₁ (hp : ℝ) θ - s₁)⁻¹ •
    F (circleMap s₁ (hp : ℝ) θ) τ)

theorem cauchyCoeff_eq_integral (F : ℂ → ℂ → ℂ) (s₁ : ℂ) (n : ℕ) (τ : ℂ) :
    cf F s₁ n τ = (2 * Real.pi * I : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, CauchyCoefficientIntegrand F s₁ n τ θ :=
  cauchyPowerSeries_apply (fun s => F s τ) s₁ (hp : ℝ) n 1

theorem cm_norm (s₁ : ℂ) (θ : ℝ) : ‖circleMap s₁ (hp : ℝ) θ - s₁‖ = 1 / 2 := by
  simp [hp_coe, circleMap_sub_center, norm_circleMap_zero]

theorem cm_ball (s₁ : ℂ) (θ : ℝ) : circleMap s₁ (hp : ℝ) θ ∈ ball s₁ 1 := by
  simp only [mem_ball, dist_eq_norm, cm_norm]; norm_num

theorem Gc_bound {F : ℂ → ℂ → ℂ} {s₁ τ : ℂ} {C : ℝ} (n : ℕ) (θ : ℝ) (hC : ∀ s ∈ ball s₁ 1, ‖F s τ‖ ≤ C) :
    ‖CauchyCoefficientIntegrand F s₁ n τ θ‖ ≤ 2 ^ n * C := by
  have h1 : ‖deriv (circleMap s₁ (hp : ℝ)) θ‖ = 1 / 2 := by
    simp [deriv_circleMap, hp_coe, norm_circleMap_zero]
  simp only [CauchyCoefficientIntegrand, norm_smul, h1, norm_pow, norm_div, norm_one, norm_inv, cm_norm]
  have := hC _ (cm_ball s₁ θ)
  norm_num
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]

theorem Gc_cont {F : ℂ → ℂ → ℂ} {s₁ τ : ℂ} (n : ℕ) (hc : ContinuousOn (fun s => F s τ) (ball s₁ 1)) :
    Continuous (CauchyCoefficientIntegrand F s₁ n τ) := by
  have hz : Continuous (circleMap s₁ (hp : ℝ)) := continuous_circleMap _ _
  have hne : ∀ θ, circleMap s₁ (hp : ℝ) θ - s₁ ≠ 0 := fun θ h0 => by
    have := cm_norm s₁ θ
    rw [h0, norm_zero] at this
    norm_num at this
  have h1 : Continuous fun θ => F (circleMap s₁ (hp : ℝ) θ) τ := hc.comp_continuous hz (cm_ball s₁)
  have h2 : Continuous fun θ => (circleMap s₁ (hp : ℝ) θ - s₁)⁻¹ := (hz.sub continuous_const).inv₀ hne
  have h3 : Continuous fun θ => 1 / (circleMap s₁ (hp : ℝ) θ - s₁) := continuous_const.div (hz.sub continuous_const) hne
  have h4 : Continuous (deriv (circleMap s₁ (hp : ℝ))) := by
    have : deriv (circleMap s₁ (hp : ℝ)) = fun θ => circleMap 0 (hp : ℝ) θ * I := by
      funext θ; simp [deriv_circleMap]
    rw [this]
    exact (continuous_circleMap _ _).mul continuous_const
  exact h4.smul ((h3.pow n).smul (h2.smul h1))

theorem differentiableOn_cauchyCoeff {F : ℂ → ℂ → ℂ} {s₁ : ℂ} {R C : ℝ} (n : ℕ)
    (h1 : ∀ s ∈ ball s₁ 1, DifferentiableOn ℂ (F s) (ball 0 R))
    (h2 : ∀ τ ∈ ball (0 : ℂ) R, DifferentiableOn ℂ (F · τ) (ball s₁ 1) ∧ ∀ s ∈ ball s₁ 1, ‖F s τ‖ ≤ C) :
    DifferentiableOn ℂ (cf F s₁ n) (ball 0 R) := by
  have : DifferentiableOn ℂ (fun τ => ∫ θ in (0 : ℝ)..2 * Real.pi, CauchyCoefficientIntegrand F s₁ n τ θ) (ball 0 R) :=
    par_diff (K := 2 ^ n * C) isOpen_ball (fun τ hτ => Gc_cont n (h2 τ hτ).1.continuousOn)
      (fun θ => ?_) (fun τ hτ θ => Gc_bound n θ (h2 τ hτ).2)
  · have h := this.const_smul (2 * Real.pi * I : ℂ)⁻¹
    exact h.congr fun τ _ => cauchyCoeff_eq_integral F s₁ n τ
  · simp only [CauchyCoefficientIntegrand, smul_eq_mul]
    exact (((h1 _ (cm_ball s₁ θ)).const_mul _).const_mul _).const_mul _

theorem norm_cauchyCoeff_le {F : ℂ → ℂ → ℂ} {s₁ τ : ℂ} {C : ℝ} (n : ℕ) (hC : ∀ s ∈ ball s₁ 1, ‖F s τ‖ ≤ C) :
    ‖cf F s₁ n τ‖ ≤ C * 2 ^ n := by
  have hpi := Real.pi_pos
  rw [cauchyCoeff_eq_integral, norm_smul]
  have h1 : ‖∫ θ in (0 : ℝ)..2 * Real.pi, CauchyCoefficientIntegrand F s₁ n τ θ‖ ≤ (2 ^ n * C) * |2 * Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => Gc_bound n θ hC
  have h2 : ‖(2 * Real.pi * I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    simp [abs_of_pos hpi]
  rw [h2, sub_zero, abs_of_pos (by positivity)] at *
  calc _ ≤ (2 * Real.pi)⁻¹ * ((2 ^ n * C) * (2 * Real.pi)) := by gcongr
    _ = _ := by field_simp

theorem half_sum {N : ℝ} : Summable fun n : ℕ => N * (1 / 2 : ℝ) ^ n :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left N

theorem cauchyCoeff_eq_cauchyPowerSeries_coeff {F : ℂ → ℂ → ℂ} {s₁ τ : ℂ} {g : ℂ → ℂ} (hg : ∀ s ∈ ball s₁ 1, g s = F s τ) (n : ℕ) :
    cf F s₁ n τ = (cauchyPowerSeries g s₁ (hp : ℝ)).coeff n := by
  have e : cf F s₁ n τ = (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(s₁, (hp : ℝ)), (1 / (z - s₁)) ^ n • (z - s₁)⁻¹ • F z τ :=
    cauchyPowerSeries_apply (fun s => F s τ) s₁ (hp : ℝ) n 1
  have e2 : (cauchyPowerSeries g s₁ (hp : ℝ)).coeff n =
      (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(s₁, (hp : ℝ)), (1 / (z - s₁)) ^ n • (z - s₁)⁻¹ • g z :=
    cauchyPowerSeries_apply g s₁ (hp : ℝ) n 1
  rw [e, e2]
  congr 1
  refine circleIntegral.integral_congr hp.2 fun z hz => ?_
  have hz' : z ∈ ball s₁ 1 := by
    have : dist z s₁ = (hp : ℝ) := hz
    rw [hp_coe] at this
    simp only [mem_ball, this]; norm_num
  simp only [hg z hz']

theorem cauchyCoeff_mul_pow_bounded {F : ℂ → ℂ → ℂ} {s₁ τ : ℂ} {g : ℂ → ℂ} (hd : Differentiable ℂ g)
    (hg : ∀ s ∈ ball s₁ 1, g s = F s τ) {T : ℝ} (hT : 1 ≤ T) : ∃ K, ∀ n, ‖cf F s₁ n τ‖ * T ^ n ≤ K := by
  have hp0 : 0 < hp := by simp [hp]
  have h := hd.hasFPowerSeriesOnBall s₁ hp0
  have hsum := (h.hasSum (y := (T : ℂ)) (by simp)).summable
  obtain ⟨K, hK⟩ := hsum.tendsto_atTop_zero.norm.bddAbove_range
  refine ⟨K, fun n => ?_⟩
  have := hK ⟨n, rfl⟩
  simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, norm_smul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith : 0 < T)] at this
  rw [cauchyCoeff_eq_cauchyPowerSeries_coeff hg, mul_comm]
  exact this

theorem hartogs_entire_extension : ∀ (F : ℂ → ℂ → ℂ) (s₁ : ℂ) (R r C : ℝ), 0 < r → r ≤ R →
  (∀ s ∈ Metric.ball s₁ 1, DifferentiableOn ℂ (F s) (Metric.ball 0 R)) →
  (∀ τ ∈ Metric.ball (0 : ℂ) R, DifferentiableOn ℂ (F · τ) (Metric.ball s₁ 1) ∧ ∀ s ∈ Metric.ball s₁ 1, ‖F s τ‖ ≤ C) →
  (∀ τ ∈ Metric.ball (0 : ℂ) r, ∃ g, Differentiable ℂ g ∧ ∀ s ∈ Metric.ball s₁ 1, g s = F s τ) →
  ∃ G : ℂ → ℂ → ℂ, (∀ s, DifferentiableOn ℂ (G s) (Metric.ball 0 R)) ∧
    ∀ τ ∈ Metric.ball (0 : ℂ) R, Differentiable ℂ (G · τ) ∧ ∀ s ∈ Metric.ball s₁ 1, G s τ = F s τ := by
  intro F s₁ R r C hr hrR h1 h2 h3
  have had := fun n => differentiableOn_cauchyCoeff (C := C) n h1 h2
  set M₀ := |C| + 1 with hM₀
  have hM : 1 ≤ M₀ := by have := abs_nonneg C; linarith
  have hab : ∀ n, ∀ τ ∈ ball (0 : ℂ) R, ‖cf F s₁ n τ‖ ≤ M₀ * 2 ^ n := by
    intro n τ hτ
    refine (norm_cauchyCoeff_le n (h2 τ hτ).2).trans ?_
    have : C ≤ M₀ := by have := le_abs_self C; linarith
    gcongr
  have has : ∀ τ ∈ ball (0 : ℂ) r, ∀ T : ℝ, 1 ≤ T → ∃ K, ∀ n, ‖cf F s₁ n τ‖ * T ^ n ≤ K := by
    intro τ hτ T hT
    obtain ⟨g, hg, hgF⟩ := h3 τ hτ
    exact cauchyCoeff_mul_pow_bounded hg hgF hT
  have hsum : ∀ τ₀ ∈ ball (0 : ℂ) R, ∀ ρ : ℝ, 0 ≤ ρ → ∃ N : ℝ, ∀ n, ∀ τ : ℂ, ‖τ‖ ≤ (‖τ₀‖ + R) / 2 → ∀ s : ℂ, ‖s - s₁‖ ≤ ρ →
      ‖cf F s₁ n τ * (s - s₁) ^ n‖ ≤ N * (1 / 2 : ℝ) ^ n := by
    intro τ₀ hτ₀ ρ hρ
    have h0 : ‖τ₀‖ < R := by simpa using hτ₀
    obtain ⟨N, hN⟩ := hartogs (S := 2 * (ρ + 1)) (R' := (‖τ₀‖ + R) / 2) hr hrR had hM (by norm_num : (1 : ℝ) ≤ 2) hab has
      (by linarith) (by linarith)
    refine ⟨N, fun n τ hτ s hs => ?_⟩
    rw [norm_mul, norm_pow]
    have h3 : ‖s - s₁‖ ^ n ≤ (2 * (ρ + 1) * (1 / 2)) ^ n := by
      gcongr
      linarith
    rw [mul_pow] at h3
    calc ‖cf F s₁ n τ‖ * ‖s - s₁‖ ^ n ≤ ‖cf F s₁ n τ‖ * ((2 * (ρ + 1)) ^ n * (1 / 2) ^ n) := by gcongr
      _ = (‖cf F s₁ n τ‖ * (2 * (ρ + 1)) ^ n) * (1 / 2) ^ n := by ring
      _ ≤ _ := by
        have := hN n τ hτ
        gcongr
  refine ⟨fun s τ => ∑' n, cf F s₁ n τ * (s - s₁) ^ n, fun s τ₀ hτ₀ => ?_, fun τ hτ => ?_⟩
  · obtain ⟨N, hN⟩ := hsum τ₀ hτ₀ (‖s - s₁‖) (norm_nonneg _)
    have h0 : ‖τ₀‖ < R := by simpa using hτ₀
    have hU : ball (0 : ℂ) ((‖τ₀‖ + R) / 2) ⊆ ball 0 R := ball_subset_ball (by linarith)
    have hd : DifferentiableOn ℂ (fun τ => ∑' n, cf F s₁ n τ * (s - s₁) ^ n) (ball 0 ((‖τ₀‖ + R) / 2)) :=
      differentiableOn_tsum_of_summable_norm half_sum (fun n => ((had n).mono hU).mul_const _) isOpen_ball
        (fun n τ hτ => hN n τ (by simpa using (mem_ball.1 hτ).le) s le_rfl)
    exact (hd.differentiableAt (isOpen_ball.mem_nhds (by simp only [mem_ball, dist_zero_right]; linarith))).differentiableWithinAt
  · have h0 : ‖τ‖ < R := by simpa using hτ
    have hG : Differentiable ℂ (fun s => ∑' n, cf F s₁ n τ * (s - s₁) ^ n) := by
      intro s₀
      obtain ⟨N, hN⟩ := hsum τ hτ (‖s₀ - s₁‖ + 1) (by positivity)
      have hd : DifferentiableOn ℂ (fun s => ∑' n, cf F s₁ n τ * (s - s₁) ^ n) (ball s₁ (‖s₀ - s₁‖ + 1)) :=
        differentiableOn_tsum_of_summable_norm half_sum (fun n => by fun_prop) isOpen_ball
          (fun n s hs => hN n τ (by linarith) s (by simpa [dist_eq_norm] using (mem_ball.1 hs).le))
      exact hd.differentiableAt (isOpen_ball.mem_nhds (by simp [dist_eq_norm]))
    refine ⟨hG, ?_⟩
    have hf := (h2 τ hτ).1
    have hp0 : 0 < hp := by simp [hp]
    have hcl : closedBall s₁ (hp : ℝ) ⊆ ball s₁ 1 := closedBall_subset_ball (by rw [hp_coe]; norm_num)
    have hps := (hf.mono hcl).hasFPowerSeriesOnBall hp0
    have hA1 : AnalyticOnNhd ℂ (fun s => ∑' n, cf F s₁ n τ * (s - s₁) ^ n) (ball s₁ 1) :=
      hG.differentiableOn.analyticOnNhd isOpen_ball
    have hA2 := hf.analyticOnNhd isOpen_ball
    have hev : (fun s => ∑' n, cf F s₁ n τ * (s - s₁) ^ n) =ᶠ[𝓝 s₁] (F · τ) := by
      filter_upwards [Metric.eball_mem_nhds s₁ hps.r_pos] with s hs
      have := hps.hasSum_sub hs
      simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff] at this
      refine Eq.trans (tsum_congr fun n => ?_) this.tsum_eq
      simp [cf, smul_eq_mul, mul_comm]
    exact hA1.eqOn_of_preconnected_of_eventuallyEq hA2 (convex_ball _ _).isPreconnected (mem_ball_self one_pos) hev

end CyclicBaseChange.I.ThreeCirclesHartogs
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
section loc
open UnitaryLift (V RealSubfieldPlacesOutside ZZ UnramifiedTraceCharacter BorelRadicalQuotientMeasure Sigma0 LT InT OddUnitaryExponentBound FamilyOverPlaces IsUnramifiedFamily IsSat invAsaiLValueAtOne yV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E}
def Lift2X (m : BorelRadicalQuotientMeasure E n) (σ0 : Sigma0 ψ n κ) (ℒ : LT E n) : Prop := ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ v : V E, UnitaryLift.Split v →
  ∀ 𝔉 : FamilyOverPlaces n v, IsUnramifiedFamily 𝔉 → ∀ y : ZZ 𝔉, UnitaryWhittaker.IsEntireDualZetaQuotient (ψ.at v) 𝔉 (𝒲 v) (ℒ.at σ v) y
def FamilyMembersTempered (m : BorelRadicalQuotientMeasure E n) (σ0 : Sigma0 ψ n κ) : Prop := ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ v, OddUnitaryExponentBound (𝒲 v) 0
def ExponentsAboveNegHalf {S : Finset (AdelicSymplecticBasics.Pl E)} (φ : UnitaryLift.Datum S n b0) : Prop := ∀ w i, -1 / 2 < (φ.z w i).re
def AsX {S : Finset (AdelicSymplecticBasics.Pl E)} (φ : UnitaryLift.Datum S n b0) : Prop := ∀ (T : Finset (RealSubfieldPlacesOutside S)) (χ : ∀ v, ZZ (φ.F v)) (L : ℂ → ℂ),
  (∀ v ∉ T, IsUnramifiedFamily (φ.F v) ∧ IsSat (φ.F v) (χ v)) →
  (L = fun s => ∏' v : {v // v ∉ T}, (invAsaiLValueAtOne (yV (φ.F v.1) (χ v.1) fun j => φ.Z v.1 j + s))⁻¹) →
  DifferentiableOn ℂ L {s | 0 < s.re} ∧ (∀ s : ℂ, 0 < s.re → L s ≠ 0) ∧ (∀ a > 0, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → ‖L s‖ ≤ C) ∧
    ∀ δ > (0 : ℝ), ∃ᶠ x : ℝ in 𝓝[>] 0, x ≤ δ * ‖L x‖
end loc
def TPackX : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (κ b0 : ℝ) (ψ : UnitaryLift.UnramifiedTraceCharacter E)
  (m : UnitaryLift.BorelRadicalQuotientMeasure E n) (σ0 : UnitaryLift.Sigma0 ψ n κ) (ℒ : UnitaryLift.LT E n) (φ : UnitaryLift.Datum σ0.S n b0), 1 ≤ n → 0 ≤ b0 → UnitaryLift.Unr E →
  UnitaryLift.Lift m σ0 ℒ → Lift2X m σ0 ℒ → FamilyMembersTempered m σ0 → UnitaryLift.GammaFactorProportionality m σ0 ℒ → ExponentsAboveNegHalf φ → UnitaryLift.InfGood ψ φ →
  ∃ pk : UnitaryLift.LocalPack m σ0 φ, pk.LocalPropertiesAtZero ℒ
def TEntX : Prop := UnitaryLift.AllL fun _ _ _ _ _ _ m σ0 ℒ => Lift2X m σ0 ℒ
def TLift3 : Prop := UnitaryLift.AllL fun _ _ _ _ _ _ m σ0 _ => FamilyMembersTempered m σ0
def ExactLiftProperty : Prop := ∀ (n d n0 : ℕ) (b0 : ℝ), 1 ≤ n → 0 ≤ b0 → UnitaryLift.ForAllUnitaryLiftData n d n0 fun _ _ _ _ _ ψ m σ0 ℒ => Lift2X m σ0 ℒ → FamilyMembersTempered m σ0 →
  ∀ (φ : UnitaryLift.Datum σ0.S n b0) g k, UnitaryLift.IsNiceWithTwistFactor m σ0 ℒ φ g k → ExponentsAboveNegHalf φ → UnitaryLift.InfGood ψ φ → AsX φ →
    ∃ σ 𝒲 z L, UnitaryLift.InT m σ0 σ 𝒲 z ∧ UnitaryLift.EntireFunctionalEquation ℒ φ σ (fun s => g s * UnitaryLift.monomialTwistFactor σ0 k z) L ∧ L (1 / 2) ≠ 0
def NonvanishingUnramifiedCM : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (T : AutomorphicTensorProduct.Types k (2 * n + 1)) (b0 : ℝ), AutomorphicTensorProduct.IsUnramifiedCMField k →
  1 ≤ n → (2 * n + 1).Prime → 0 ≤ b0 → ∃ κ0 : ℕ, ∀ l : AutomorphicTensorProduct.ArithProgressionWeights k, (∀ φ, κ0 ≤ l.st φ) → ∀ φ : AutomorphicTensorProduct.Datum T.S n b0, AutomorphicTensorProduct.Nice T l φ →
  ExponentsAboveNegHalf (UnitaryLift.ofIsobaricDatum φ) → AsX (UnitaryLift.ofIsobaricDatum φ) → (∀ ψ : UnitaryLift.UnramifiedTraceCharacter k, UnitaryLift.InfGood ψ (UnitaryLift.ofIsobaricDatum φ)) →
  ∃ τ z, AutomorphicTensorProduct.TwZ T l τ z ∧ ∀ g L, φ.IsFunctionalEquationContinuation τ g L → L (1 / 2) ≠ 0
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U)
def QuadraticRestrictionCharacterExists : Prop := ForallUnramifiedCM fun k _ _ => ∃ ξ : Hecke k, UH ξ ∧ ∀ w, ξ.Unr w → ξ.Unr (cv w) →
  (cv w = w → (lch ξ w (SymplecticTransfer.unif w) : ℂ) = -1) ∧ (cv w ≠ w → (lch ξ w (SymplecticTransfer.unif w) : ℂ) * lch ξ (cv w) (SymplecticTransfer.unif (cv w)) = 1)
def NonvanishingEvenCM : Prop := ForallUnramifiedCM fun k _ _ => ∀ (n : ℕ) (T : Types k (2 * n + 1)) (Y : Multiset (CF k × ℝ)), 1 ≤ n → Even n → (2 * n + 1).Prime →
  (∀ p ∈ Y, p.1.f.Unitary ∧ 0 ≤ p.2 ∧ p.2 < 1 / 2 ∧ ∀ v ∉ T.S, (p.1.f.loc v).Sph) → 2 * (Y.map fun p => p.1.rk).sum ≤ n →
  ∃ κ0 : ℕ, ∀ l : ArithProgressionWeights k, (∀ φ, κ0 ≤ l.st φ) → ∃ χ τ, Fin0 χ ∧ Tw T l τ ∧ ∀ p ∈ Y, ∀ P Pd ε f, RankinSelbergTheory.AreFiniteLocalFactors τ (p.1.f.tw χ) P Pd ε →
    Differentiable ℂ f → RankinSelbergTheory.HasEulerProductFarRight P 1 f → f (1 / 2 + p.2) ≠ 0
def IsFinitePartLFunction {k : Fld} [NumberField k] {N m : ℕ} (τ : Cusp k (Fin N)) (σ : Cusp k (Fin m)) (f : ℂ → ℂ) : Prop :=
  ∃ P Pd ε, RankinSelbergTheory.AreFiniteLocalFactors τ σ P Pd ε ∧ Differentiable ℂ f ∧ RankinSelbergTheory.HasEulerProductFarRight P 1 f
def ZeroForcedByFormalParameter : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (n : ℕ) (T : Types k (2 * n + 1)) (π ρ : CF k) (B : Isob k) (w : CP k) (ν t : ℝ),
  (2 * n + 1).Prime → π.f.Unitary → ρ.f.Unitary → IsWeakTensorProduct₂ {π} {ρ} B → π.rk * ρ.rk ≤ n → (∀ v ∉ T.S, SphI {π, ρ} v ∧ SphI B v) →
  0 ≤ ν → 0 ≤ t → ((0 : ℤ), (-ν : ℂ)) ∈ π.f.parC w → ((0 : ℤ), (-t : ℂ)) ∈ ρ.f.parC w → ∀ (l : ArithProgressionWeights k) χ τ, (∀ φ, l.c φ = 0 ∧ 1 ≤ l.st φ) →
  Fin0 χ → Tw T l τ → ∃ σ ∈ B, ∃ f, IsFinitePartLFunction τ ((uu σ).tw χ) f ∧ f (ν + t + yy σ) = 0
def ZeroMirrorImage : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (n : ℕ) (T : Types k (2 * n + 1)) (σ : CF k) (x : ℝ), (2 * n + 1).Prime → σ.f.Unitary →
  σ.rk ≤ n → (∀ v ∉ T.S, (σ.f.loc v).Sph) → x < 1 / 2 → -1 < x → (∀ w, ∀ a ∈ σ.f.parC w, a.2.im ≠ 0 ∨ 0 < x + a.2.re) →
  ∃ κ0 : ℕ, ∀ (l : ArithProgressionWeights k) χ τ f, (∀ φ, l.c φ = 0 ∧ κ0 ≤ l.st φ) → Fin0 χ → Tw T l τ → IsFinitePartLFunction τ (σ.f.tw χ) f → f x = 0 → f (1 - x) = 0
def TwistsTempered : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (n : ℕ) (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) τ (u : τ.Unitary),
  (∀ φ, 1 ≤ l.st φ) → Tw T l τ → TotallyRealAndCMFunctoriality.Tempered ⟨⟨2 * n + 1, τ⟩, Nat.succ_pos _, u⟩
def ComplexExponentsAddSplit : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (π ρ : CF k) (B : Isob k) (w : CP k) (ν t : ℝ), π.f.Unitary → ρ.f.Unitary →
  IsWeakTensorProduct₂ {π} {ρ} B → (∀ v, Split v ∨ SphI {π, ρ} v) → 0 ≤ ν → 0 ≤ t → ((0 : ℤ), (-ν : ℂ)) ∈ π.f.parC w →
  ((0 : ℤ), (-t : ℂ)) ∈ ρ.f.parC w → ∃ σ ∈ B, ∃ w', ∃ c ∈ σ.f.parC w', c.2.im = 0 ∧ c.2.re ≤ -(ν + t)
def ComplexExponentsAdd : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (π ρ : CF k) (B : Isob k) (w : CP k), π.f.Unitary → ρ.f.Unitary → IsWeakTensorProduct₂ {π} {ρ} B →
  ∀ a ∈ π.f.parC w, ∀ b ∈ ρ.f.parC w, a.2.re ≤ 0 → b.2.re ≤ 0 →
  ∃ σ ∈ B, ∃ c ∈ σ.f.parC w, c.2.re ≤ a.2.re + b.2.re
def InfinitePlaceExponentBound : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (π : CF k) (δ : ℝ), π.f.Unitary → ExponentBoundAE {π} δ → ∀ w, ∀ a ∈ π.f.parC w, |a.2.re| ≤ δ
end CyclicBaseChange
end
end
section
open NumberField Filter
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
open AutomorphicTensorProduct CharactersWithLocalConditions
def IrrAt {k : Fld} [NumberField k] [IsCMField k] {S : Finset (AutomorphicTensorProduct.Pl k)} {n : ℕ} {b0 : ℝ} (φ : AutomorphicTensorProduct.Datum S n b0) (w : SymplecticTransfer.Pf k S) : Prop :=
  ∀ Q ≤ φ.P w, SymplecticTransfer.IsRightInvariantSpace Q → Q = ⊥ ∨ Q = φ.P w
def NonvanishingUnramifiedCMOrder : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (n : ℕ) (T : AutomorphicTensorProduct.Types k (2 * n + 1)) (b0 : ℝ), AutomorphicTensorProduct.IsUnramifiedCMField k →
  1 ≤ n → (2 * n + 1).Prime → 0 ≤ b0 → ∃ κ0 : ℕ, ∀ l : AutomorphicTensorProduct.ArithProgressionWeights k, (∀ φ, κ0 ≤ l.st φ) → ∃ B : Finset (AutomorphicTensorProduct.Pl k),
  ∀ φ : AutomorphicTensorProduct.Datum T.S n b0, AutomorphicTensorProduct.Nice T l φ → ExponentsAboveNegHalf (UnitaryLift.ofIsobaricDatum φ) → AsX (UnitaryLift.ofIsobaricDatum φ) → (∀ ψ : UnitaryLift.UnramifiedTraceCharacter k, UnitaryLift.InfGood ψ (UnitaryLift.ofIsobaricDatum φ)) →
  (∀ w, (w.1 ∈ B ∨ ¬ (φ.fam w).Unr ∨ ∃ w', w'.1 = cv w.1 ∧ ¬ (φ.fam w').Unr) → IrrAt φ w) →
  ∃ τ z, AutomorphicTensorProduct.TwZ T l τ z ∧ ∀ g L, φ.IsFunctionalEquationContinuation τ g L → L (1 / 2) ≠ 0
def GenericConstituentReplacement : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (n : ℕ) (T : AutomorphicTensorProduct.Types k (2 * n + 1)) (l : AutomorphicTensorProduct.ArithProgressionWeights k) (b0 : ℝ)
  (φ : AutomorphicTensorProduct.Datum T.S n b0) (B : Finset (AutomorphicTensorProduct.Pl k)), 1 ≤ n → AutomorphicTensorProduct.Nice T l φ → ∃ φ' : AutomorphicTensorProduct.Datum T.S n b0,
  (∀ w, w.1 ∉ B ∨ (φ'.fam w).Unr → φ'.fam w = φ.fam w ∧ HEq (φ'.z w) (φ.z w)) ∧ (∀ w, w.1 ∈ B → IrrAt φ' w) ∧
  (ExponentsAboveNegHalf (UnitaryLift.ofIsobaricDatum φ) → ExponentsAboveNegHalf (UnitaryLift.ofIsobaricDatum φ')) ∧ AutomorphicTensorProduct.Nice T l φ' ∧
  ∀ τ z, AutomorphicTensorProduct.TwZ T l τ z → (∀ g L, φ'.IsFunctionalEquationContinuation τ g L → L (1 / 2) ≠ 0) → ∀ g L, φ.IsFunctionalEquationContinuation τ g L → L (1 / 2) ≠ 0
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
def projectionDatum (X Y : Multiset (ℤ × ℂ)) (c : ℤ × ℂ) : ℕ := (X.bind fun x => Y.map fun y => x + y).count c
def FinitePartVanishesToPoleOrder : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] (n m : ℕ) (a : Cusp k (Fin n)) (π : Cusp k (Fin m)) (f : ℂ → ℂ),
  0 < m → m < n → a.Unitary → π.Unitary → (∀ w, (∀ x ∈ a.parC w, |x.2.re| ≤ 1 / 4) ∧ ∀ y ∈ π.parC w, |y.2.re| ≤ 1 / 4) →
  IsFinitePartLFunction a π f → ((∑ w, projectionDatum (a.parC w) (π.parC w) (0, -1 / 2) : ℕ) : ℕ∞) ≤ analyticOrderAt f (1 / 2)
def SmI : Prop := ∀ X Y : Multiset (ℤ × ℂ), (∀ x ∈ X + Y, |x.2.re| < 1 / 2) → pz X = pz Y → antiholomorphicExponents X = antiholomorphicExponents Y → X = Y
def ZeroOrderAtHalf : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (n : ℕ) (T : Types k (2 * n + 1)) (π ρ : CF k) (B : Isob k),
  (2 * n + 1).Prime → π.f.Unitary → ρ.f.Unitary → IsWeakTensorProduct₂ {π} {ρ} B → π.rk * ρ.rk ≤ n → (∀ v ∉ T.S, SphI {π, ρ} v ∧ SphI B v) →
  (∀ w, (∀ x ∈ π.f.parC w, |x.2.re| ≤ 1 / 4) ∧ ∀ y ∈ ρ.f.parC w, |y.2.re| ≤ 1 / 4) → ∀ (l : ArithProgressionWeights k) χ τ (f : CF k → ℂ → ℂ),
  (∀ φ, l.c φ = 0 ∧ 1 ≤ l.st φ) → Fin0 χ → Tw T l τ → (∀ σ ∈ B, IsFinitePartLFunction τ ((uu σ).tw χ) (f σ)) →
  ((∑ w, projectionDatum (π.f.parC w) (ρ.f.parC w) (0, -1 / 2) : ℕ) : ℕ∞) ≤ (B.map fun σ => analyticOrderAt (f σ) (1 / 2 + yy σ)).sum
def ZeroMirrorImageOrder : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (n : ℕ) (T : Types k (2 * n + 1)) (σ : CF k) (x : ℝ), (2 * n + 1).Prime → σ.f.Unitary →
  σ.rk ≤ n → (∀ v ∉ T.S, (σ.f.loc v).Sph) → 0 < x → x < 1 / 2 → ∃ κ0 : ℕ, ∀ (l : ArithProgressionWeights k) χ τ f, (∀ φ, l.c φ = 0 ∧ κ0 ≤ l.st φ) →
  Fin0 χ → Tw T l τ → IsFinitePartLFunction τ (σ.f.tw χ) f → f (1 - x) ≠ 0 → analyticOrderAt f x = (∑ w, (σ.f.parC w).count (0, (-x : ℂ)) : ℕ)
def MultiplicityDominanceSplit : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (π ρ : CF k) (B : Isob k), π.f.Unitary → ρ.f.Unitary → IsWeakTensorProduct₂ {π} {ρ} B →
  (∀ v, Split v ∨ SphI {π, ρ} v) → (∀ w, (∀ x ∈ π.f.parC w, |x.2.re| ≤ 1 / 4) ∧ ∀ y ∈ ρ.f.parC w, |y.2.re| ≤ 1 / 4) →
  (∀ σ ∈ B, |yy σ| ≤ 1 / 4 ∧ ∀ w, ∀ x ∈ (uu σ).parC w, |x.2.re| ≤ 1 / 4) →
  ∑ w, projectionDatum (π.f.parC w) (ρ.f.parC w) (0, -1 / 2) ≤ ∑ w, (TotallyRealFunctoriality.coI B w).count (0, -1 / 2)
def MultiplicityDominanceAtPlace : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (π ρ : CF k) (B : Isob k) (w : CP k) (c : ℤ × ℂ), π.f.Unitary → ρ.f.Unitary →
  IsWeakTensorProduct₂ {π} {ρ} B → (∀ w, (∀ x ∈ π.f.parC w, |x.2.re| ≤ 1 / 4) ∧ ∀ y ∈ ρ.f.parC w, |y.2.re| ≤ 1 / 4) →
  (∀ σ ∈ B, |yy σ| ≤ 1 / 4 ∧ ∀ w, ∀ x ∈ (uu σ).parC w, |x.2.re| ≤ 1 / 4) → c.2.re = -1 / 2 →
  projectionDatum (π.f.parC w) (ρ.f.parC w) c ≤ (TotallyRealFunctoriality.coI B w).count c
def NoTypeOneComplexPlace : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (ρ : CF k) (φ : k →+* ℂ), ρ.f.Unitary → ¬ ∀ e ∈ exI φ ρ, ∃ m : ℤ, e = 1 / 4 + m / 2
def TemperedOfHalfIntegralAtInfinity : Prop := AllK fun k _ => IsTotallyRealOrCM₂ k → ∀ π : UC k, (∃ φ, ∀ e ∈ exI φ (ofUnitaryCusp π), ∃ m : ℤ, 2 * e = m) → TotallyRealAndCMFunctoriality.Tempered π
end CyclicBaseChange
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
namespace ParameterMultisetUniqueness
open AutomorphicRepresentationsGL
theorem key {X Y : Multiset (ℤ × ℂ)} (h : ∀ y ∈ Y, |y.2.re| < 1 / 2) (hp : pz X = pz Y) (hq : antiholomorphicExponents X = antiholomorphicExponents Y)
    {x : ℤ × ℂ} (hx : x ∈ X) (mx : ∀ y ∈ Y, y.1 ≤ x.1) : x ∈ Y := by
  have a1 : x.2 + (x.1 : ℂ) / 2 ∈ pz Y := hp ▸ Multiset.mem_map_of_mem (fun a : ℤ × ℂ => a.2 + (a.1 : ℂ) / 2) hx
  have a2 : x.2 - (x.1 : ℂ) / 2 ∈ antiholomorphicExponents Y := hq ▸ Multiset.mem_map_of_mem (fun a : ℤ × ℂ => a.2 - (a.1 : ℂ) / 2) hx
  obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 a1
  obtain ⟨y', hy', e'⟩ := Multiset.mem_map.1 a2
  by_cases c : y.1 = x.1
  · have : y = x := by
      refine Prod.ext c ?_
      rw [c] at e
      exact add_right_cancel e
    exact this ▸ hy
  by_cases c' : y'.1 = x.1
  · have : y' = x := by
      refine Prod.ext c' ?_
      rw [c'] at e'
      exact sub_left_injective e'
    exact this ▸ hy'
  exfalso
  have l1 : (y.1 : ℝ) + 1 ≤ x.1 := by exact_mod_cast lt_of_le_of_ne (mx y hy) c
  have l2 : (y'.1 : ℝ) + 1 ≤ x.1 := by exact_mod_cast lt_of_le_of_ne (mx y' hy') c'
  have r1 := congrArg Complex.re e
  have r2 := congrArg Complex.re e'
  have d2 : ((2 : ℂ)).re = 2 := rfl
  simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.intCast_re] at r1 r2
  have b1 := abs_lt.1 (h y hy)
  have b2 := abs_lt.1 (h y' hy')
  linarith [b1.1, b1.2, b2.1, b2.2]
theorem aux : ∀ (n : ℕ) (X Y : Multiset (ℤ × ℂ)), Multiset.card X = n → (∀ x ∈ X + Y, |x.2.re| < 1 / 2) →
    pz X = pz Y → antiholomorphicExponents X = antiholomorphicExponents Y → X = Y := by
  intro n
  induction n with
  | zero =>
    intro X Y c _ hp _
    have c2 : Multiset.card Y = 0 := by
      have := congrArg Multiset.card hp
      simp only [pz, Multiset.card_map] at this
      omega
    rw [Multiset.card_eq_zero.1 c, Multiset.card_eq_zero.1 c2]
  | succ n ih =>
    intro X Y c h hp hq
    have ne : (X + Y).toFinset.Nonempty := by
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < Multiset.card X)
      exact ⟨x, Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inl hx))⟩
    obtain ⟨x, hx, mx⟩ := Finset.exists_max_image _ (fun a : ℤ × ℂ => a.1) ne
    have hx' := Multiset.mem_add.1 (Multiset.mem_toFinset.1 hx)
    have mX : ∀ y ∈ X, y.1 ≤ x.1 := fun y m => mx y (Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inl m)))
    have mY : ∀ y ∈ Y, y.1 ≤ x.1 := fun y m => mx y (Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inr m)))
    have bX : ∀ y ∈ X, |y.2.re| < 1 / 2 := fun y m => h y (Multiset.mem_add.2 (Or.inl m))
    have bY : ∀ y ∈ Y, |y.2.re| < 1 / 2 := fun y m => h y (Multiset.mem_add.2 (Or.inr m))
    have iX : x ∈ X := hx'.elim id fun m => key bX hp.symm hq.symm m mX
    have iY : x ∈ Y := hx'.elim (fun m => key bY hp hq m mY) id
    obtain ⟨X', rfl⟩ := Multiset.exists_cons_of_mem iX
    obtain ⟨Y', rfl⟩ := Multiset.exists_cons_of_mem iY
    have e : X' = Y' := ih X' Y' (by simpa using c)
      (fun y m => by
        rcases Multiset.mem_add.1 m with m | m
        · exact bX y (Multiset.mem_cons_of_mem m)
        · exact bY y (Multiset.mem_cons_of_mem m))
      (by simpa [pz] using hp) (by simpa [antiholomorphicExponents] using hq)
    rw [e]
end ParameterMultisetUniqueness
theorem smI : SmI := fun X Y h hp hq => ParameterMultisetUniqueness.aux _ X Y rfl h hp hq
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.ExactUnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (V Ov cO cP chosenPlaceAbove₂ Split residueCardAbove invAsaiLValueAtOne yV zc Datum RealSubfieldPlacesOutside ZZ)
open UnitaryConverseTheorem UnitaryConverseTheorem.UnitaryConverseAssembly
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {κ b00 : ℝ} {ψ : UnitaryLift.UnramifiedTraceCharacter E} {m : UnitaryLift.BorelRadicalQuotientMeasure E n} {σ0 : UnitaryLift.Sigma0 ψ n κ}
theorem core (φ : Datum σ0.S n b00) (pk : UnitaryLift.LocalPack m σ0 φ) {ς : ℝ} (hς : 0 < ς)
    (L1 : DifferentiableOn ℂ (fun s => ∏' v, pk.ℓA v s) {s | 0 < s.re})
    (L2 : ∀ s : ℂ, 0 < s.re → ∏' v, pk.ℓA v s ≠ 0)
    (L3 : ∀ a > 0, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → ‖∏' v, pk.ℓA v s‖ ≤ C)
    (k : RealSubfieldPlacesOutside σ0.S → ℕ) (r : RealSubfieldPlacesOutside σ0.S → ℂ → ℂ) (dr : ∀ v, Differentiable ℂ (r v)) (r0 : ∀ v, r v (0 : ℝ) ≠ 0)
    (er : ∀ v s, pk.p v s = (s - (0 : ℝ)) ^ k v * r v s)
    (hfreq : (0 : ℝ) = 0 → ∀ δ > (0 : ℝ), ∃ᶠ x : ℝ in 𝓝[>] 0, x ≤ δ * ‖(fun s => ∏' v, pk.ℓA v s) x‖)
    {P : LocalFunctionSpaces σ0.S n} {𝒢 : SemilocalUnitaryGroup σ0.S n} {b0 b1 κ' : ℝ}
    (hN : ∀ Q L : ℂ → ℂ, Differentiable ℂ Q → Q (0 : ℝ) ≠ 0 → CellEstimates.ExpPolynomialsAndLatticeHeights.Rapid Q 0 ς →
      DifferentiableOn ℂ L {s | 0 < s.re} → (∀ s : ℂ, 0 < s.re → L s ≠ 0) →
      (∀ a > 0, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → ‖L s‖ ≤ C) →
      ((0 : ℝ) = 0 → ∀ δ > (0 : ℝ), ∃ᶠ x : ℝ in 𝓝[>] 0, x ≤ δ * ‖L x‖) →
      IsEmpty (KernelIdentityFamily P 𝒢 b0 b1 ς κ' (CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral ς fun s => (s - (0 : ℝ))⁻¹ * Q s * L s)))
    (hne : Nonempty (KernelIdentityFamily P 𝒢 b0 b1 ς κ' (CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral ς fun s =>
      h0 0 (∑ v ∈ pk.T, k v + 1) s * (∏ v ∈ pk.T, pk.p v s) * ∏' v, pk.ℓA v s))) : False := by
  have lp := fun v : RealSubfieldPlacesOutside σ0.S => LocalFactorsTheory.laurentEntire _ _ (SymplecticTransfer.one_lt_residueCard₇ _) (pk.hp v).1
  have ep : ∀ s, ∏ v ∈ pk.T, pk.p v s = (s - (0 : ℝ)) ^ (∑ v ∈ pk.T, k v) * ∏ v ∈ pk.T, r v s := fun s => by
    simp only [er, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have dR : Differentiable ℂ fun s => ∏ v ∈ pk.T, r v s := Differentiable.fun_finsetProd fun v _ => dr v
  have bp : LocalFactorsTheory.BddStrips fun s => ∏ v ∈ pk.T, pk.p v s := fun x y => by
    choose B hB using fun v => (lp v).2.2 x y
    exact ⟨∏ v ∈ pk.T, B v, fun s h1 h2 => by
      rw [norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => hB v s h1 h2⟩
  have rQ : CellEstimates.ExpPolynomialsAndLatticeHeights.Rapid (fun s => Complex.exp (s ^ 2) * ∏ v ∈ pk.T, r v s) 0 ς := by
    have := TemperedForms.rapid_P bp dR.continuous ep one_pos ς
    simpa only [Complex.ofReal_one, Complex.one_cpow, mul_one] using this
  have hE := hN (fun s => Complex.exp (s ^ 2) * ∏ v ∈ pk.T, r v s) (fun s => ∏' v, pk.ℓA v s)
    ((by fun_prop : Differentiable ℂ fun s : ℂ => Complex.exp (s ^ 2)).mul dR)
    (mul_ne_zero (Complex.exp_ne_zero _) (Finset.prod_ne_zero_iff.2 fun v _ => r0 v)) rQ L1 L2 L3 hfreq
  have e : (CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral ς fun s => h0 0 (∑ v ∈ pk.T, k v + 1) s * (∏ v ∈ pk.T, pk.p v s) * ∏' v, pk.ℓA v s) =
      CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral ς fun s => (s - (0 : ℝ))⁻¹ * (Complex.exp (s ^ 2) * ∏ v ∈ pk.T, r v s) * ∏' v, pk.ℓA v s := by
    funext u
    unfold CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral
    congr 2
    funext y
    have ne : ((ς : ℂ) + y * Complex.I) - (0 : ℝ) ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp at this
      linarith
    congr 1
    generalize ((ς : ℂ) + y * Complex.I) = s at ne ⊢
    simp only [UnitaryConverseTheorem.h0, ep, pow_succ]
    field_simp
  rw [e] at hne
  exact hE.false hne.some
theorem step (hPk : AveragingDataFromIdentity) (hU : UnitaryLift.Unr E) {ℒ : UnitaryLift.LT E n} (hn : 1 ≤ n) (hb : 0 ≤ b00) (φ : Datum σ0.S n b00)
    (pk : UnitaryLift.LocalPack m σ0 φ) {ς κ' : ℝ} (hς : b00 + 2 ≤ ς)
    (hκ' : 0 ≤ κ') {g : ℂ → ℂ} {kk : Pl E → ℤ} (hAB : SectionSeriesIdentity pk ℒ g kk κ' ς)
    (L1 : DifferentiableOn ℂ (fun s => ∏' v, pk.ℓA v s) {s | 0 < s.re})
    (L2 : ∀ s : ℂ, 0 < s.re → ∏' v, pk.ℓA v s ≠ 0)
    (L3 : ∀ a > 0, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → ‖∏' v, pk.ℓA v s‖ ≤ C)
    (hOrd : ∀ k : RealSubfieldPlacesOutside σ0.S → ℕ, (∀ v, (k v : ℕ∞) = analyticOrderAt (pk.p v) ((0 : ℝ) : ℂ)) →
      ∀ ξ ∈ pk.𝔛, ∃ d : pk.AdmissibleSectionData ℒ ξ, Ord d g kk 0 (∑ v ∈ pk.T, k v + 1))
    (hfreq : ∀ δ > (0 : ℝ), ∃ᶠ x : ℝ in 𝓝[>] 0, x ≤ δ * ‖∏' v, pk.ℓA v x‖)
    (hN : ∀ 𝒢 : SemilocalUnitaryGroup σ0.S n, CjS σ0.S → ∀ (P : LocalFunctionSpaces σ0.S n) (Q L : ℂ → ℂ) (s0 : ℝ), LocFam P → 0 ≤ s0 →
      s0 < 1 / 2 → Differentiable ℂ Q → Q s0 ≠ 0 → CellEstimates.ExpPolynomialsAndLatticeHeights.Rapid Q 0 ς →
      DifferentiableOn ℂ L {s | 0 < s.re} → (∀ s : ℂ, 0 < s.re → L s ≠ 0) →
      (∀ a > 0, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → ‖L s‖ ≤ C) →
      (s0 = 0 → ∀ δ > (0 : ℝ), ∃ᶠ x : ℝ in 𝓝[>] 0, x ≤ δ * ‖L x‖) →
      IsEmpty (KernelIdentityFamily P 𝒢 b00 (b00 + n ^ 2) ς κ' (CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral ς fun s => (s - s0)⁻¹ * Q s * L s))) : False := by
  have lp := fun v : RealSubfieldPlacesOutside σ0.S => LocalFactorsTheory.laurentEntire _ _ (SymplecticTransfer.one_lt_residueCard₇ _) (pk.hp v).1
  choose k r hk dr r0 er using fun v => TemperedForms.fac' (lp v).1 (pk.hp v).2.1 ((0 : ℝ) : ℂ)
  obtain ⟨hLF, hCj, 𝒢, ⟨pkk⟩⟩ := hPk E n κ κ' b00 ς 0 (∑ v ∈ pk.T, k v + 1) ψ m σ0 ℒ φ pk g kk hn hU hb
    hς hκ' (by norm_num) hAB (hOrd k fun v => hk v)
  exact core φ pk (by linarith) L1 L2 L3 k r dr r0 er (fun _ => hfreq)
    (fun Q L => hN 𝒢 hCj (φ.P ψ) Q L 0 hLF le_rfl (by norm_num)) ⟨pkk⟩
theorem exactLiftProperty_of_unitaryZetaEquation (h31 : UnitaryZetaEquation) (hPa : TPackX) (h36 : UnitarySeriesHypotheses) (hPk : AveragingDataFromIdentity) (hNv : NonvanishingFromIdentity) : ExactLiftProperty := by
  intro n d n0 b0 hn hb0
  have hb1 : (0 : ℝ) ≤ b0 + n ^ 2 := by positivity
  obtain ⟨ςN, hςN⟩ := hNv n d b0 (b0 + n ^ 2) hn hb0 hb1
  obtain ⟨ςS, hςS⟩ := h36 n d n0 b0 hn hb0
  obtain ⟨κN, hκN⟩ := hςN (max (max ςN ςS) (b0 + 2)) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨κS, hκS⟩ := hςS (max (max ςN ςS) (b0 + 2)) ((le_max_right _ _).trans (le_max_left _ _)) (max κN 0)
  obtain ⟨κE, hκE⟩ := h31 n d n0 hn
  refine ⟨max κS κE, fun κ hκ E _ _ _ hU hd ψ m σ0 ℒ hc hL hL2 hL3 φ g kk hNice hLow hIG hAs => ?_⟩
  by_contra hcon
  push Not at hcon
  have e31 := hκE κ (le_of_max_le_right hκ) E hU hd ψ m σ0 ℒ hc hL
  obtain ⟨pk, hP⟩ := hPa E n κ b0 ψ m σ0 ℒ φ hn hb0 hU hL hL2 hL3 e31 hLow hIG
  have hAB := hκS κ (le_of_max_le_left hκ) E hU hd ψ m σ0 ℒ hc hL φ g kk hNice pk
  obtain ⟨⟨χ, hχ⟩, hP2⟩ := id hP
  have key : ∀ x : ℂ, ∏' v, pk.ℓA v x = ∏' v : {v // v ∉ pk.T},
      (invAsaiLValueAtOne (yV (φ.F v.1) (χ v.1) fun j => φ.Z v.1 j + x))⁻¹ := fun x => by
    rw [← tprod_subtype_eq_of_mulSupport_subset (s := {v | v ∉ pk.T}) (f := fun v => pk.ℓA v x)
      fun v hv h => hv (congrFun (pk.hA.1 v h) x)]
    exact tprod_congr fun v => by rw [(hχ v.1 v.2).2.2.2.2]
  obtain ⟨L1, L2, L3, L4⟩ := hAs pk.T χ (fun s => ∏' v, pk.ℓA v s)
    (fun v hv => ⟨(hχ v hv).2.1, (hχ v hv).2.2.1⟩) (funext key)
  refine step hPk hU hn hb0 φ pk (le_max_right _ _) (le_max_right _ _) hAB L1 L2 L3 ?_ L4
    (fun 𝒢 => hκN (max κN 0) (le_max_left _ _) E σ0.S 𝒢 hd)
  intro k hk ξ hξ
  obtain ⟨dd, hdd⟩ := hP2 ξ hξ
  refine ⟨dd, fun σ 𝒲 z L hT hFE W R hWR => ?_⟩
  have hL0 : L (1 / 2) = 0 := hcon σ 𝒲 z L hT hFE
  have o1 : 1 ≤ analyticOrderAt L (1 / 2 + ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, add_zero, Order.one_le_iff_ne_zero]
    exact (hFE.1.analyticAt _).analyticOrderAt_ne_zero.2 hL0
  have o2 : ∀ v ∈ pk.T, (k v : ℕ∞) ≤ analyticOrderAt (R v) ((0 : ℝ) : ℂ) := fun v hv => by
    rw [hk v, Complex.ofReal_zero]
    exact hdd σ 𝒲 z hT v hv (W v) (hWR v).1 (R v) (hWR v).2.1 (hWR v).2.2
  push_cast
  rw [add_comm (analyticOrderAt L _)]
  exact add_le_add (Finset.sum_le_sum o2) o1
end CyclicBaseChange.ExactUnitaryLift
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.UnramifiedBlockEpsilon
open UnitaryLift (V RealSubfieldPlacesOutside ZZ FamilyOverPlaces IsUnramifiedFamily IsSat invAsaiLValueAtOne yV Ov FamilyBlockIndex cO Datum)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {b0 : ℝ} {S : Finset (AdelicSymplecticBasics.Pl E)}
theorem sig {v : V E} {𝔉₁ 𝔉₂ : FamilyOverPlaces n v} (a : ∀ w, Fin (𝔉₁ w).β.r → ℂ) (b : ∀ w, Fin (𝔉₂ w).β.r → ℂ)
    (h : ∀ w, 𝔉₁ w = 𝔉₂ w ∧ HEq (a w) (b w)) :
    𝔉₁ = 𝔉₂ ∧ HEq (fun j : FamilyBlockIndex 𝔉₁ => a j.1 j.2) (fun j : FamilyBlockIndex 𝔉₂ => b j.1 j.2) := by
  obtain rfl : 𝔉₁ = 𝔉₂ := funext fun w => (h w).1
  obtain rfl : a = b := funext fun w => eq_of_heq (h w).2
  exact ⟨rfl, HEq.rfl⟩
theorem tr_v {v : V E} {𝔉₁ 𝔉₂ : FamilyOverPlaces n v} (z₁ : ZZ 𝔉₁) (z₂ : ZZ 𝔉₂) (χ₁ : ZZ 𝔉₁) (e : 𝔉₁ = 𝔉₂) (hz : HEq z₁ z₂) :
    ∃ χ₂ : ZZ 𝔉₂, (IsSat 𝔉₁ χ₁ → IsSat 𝔉₂ χ₂) ∧ (IsUnramifiedFamily 𝔉₁ → IsUnramifiedFamily 𝔉₂) ∧ yV 𝔉₂ χ₂ z₂ = yV 𝔉₁ χ₁ z₁ ∧
      ∀ s : ℂ, yV 𝔉₂ χ₂ (fun j => z₂ j + s) = yV 𝔉₁ χ₁ (fun j => z₁ j + s) := by
  subst e
  obtain rfl := eq_of_heq hz
  exact ⟨χ₁, id, id, rfl, fun _ => rfl⟩
variable {D₁ D₂ : Datum S n b0}
theorem asX_of_eq_at_unramified (H : ∀ w, (D₂.fam w).Unr → D₂.fam w = D₁.fam w ∧ HEq (D₂.z w) (D₁.z w)) (h : AsX D₁) : AsX D₂ := by
  intro T χ L hT hL
  have ex : ∀ v, ∃ χ₁ : ZZ (D₁.F v), v ∉ T → IsSat (D₁.F v) χ₁ ∧ IsUnramifiedFamily (D₁.F v) ∧
      ∀ s : ℂ, yV (D₁.F v) χ₁ (fun j => D₁.Z v j + s) = yV (D₂.F v) (χ v) (fun j => D₂.Z v j + s) := fun v => by
    by_cases hv : v ∈ T
    · exact ⟨0, fun c => absurd hv c⟩
    · have e := sig (𝔉₁ := D₂.F v) (𝔉₂ := D₁.F v) (fun w => D₂.z (v.pf w)) (fun w => D₁.z (v.pf w))
        fun w => H _ ((hT v hv).1 w)
      obtain ⟨χ₂, a, b, -, c⟩ := tr_v (D₂.Z v) (D₁.Z v) (χ v) e.1 e.2
      exact ⟨χ₂, fun _ => ⟨a (hT v hv).2, b (hT v hv).1, c⟩⟩
  choose χ₁ hχ using ex
  refine h T χ₁ L (fun v hv => ⟨(hχ v hv).2.1, (hχ v hv).1⟩) (hL.trans (funext fun s => ?_))
  exact tprod_congr fun v => by rw [(hχ v.1 v.2).2.2 s]
theorem inf_tr (H : ∀ w, (D₂.fam w).Unr → D₂.fam w = D₁.fam w ∧ HEq (D₂.z w) (D₁.z w)) {ψ : UnitaryLift.UnramifiedTraceCharacter E}
    (h : UnitaryLift.InfGood ψ D₁) : UnitaryLift.InfGood ψ D₂ := by
  have hB : {w : AdelicSymplecticBasics.Pl E | ∃ h : w ∉ S, ¬ (D₂.fam ⟨w, h⟩).Unr}.Finite := by
    have : {w : SymplecticTransfer.Pf E S | ¬ (D₂.fam w).Unr}.Finite := D₂.unr
    refine (this.image Subtype.val).subset ?_
    rintro w ⟨h, hw⟩
    exact ⟨⟨w, h⟩, hw, rfl⟩
  have bad := UnitaryConverseTheorem.KD.finite_places_below_of_finite (S := S) hB
  refine (h.diff bad).mono ?_
  rintro v ⟨⟨h1, h2, χ, h3, h4⟩, h5⟩
  have hu : ∀ w, (D₂.F v w).Unr := fun w => by
    by_contra c
    exact h5 ⟨w, v.2 _ w.2, c⟩
  have e := sig (𝔉₁ := D₂.F v) (𝔉₂ := D₁.F v) (fun w => D₂.z (v.pf w)) (fun w => D₁.z (v.pf w)) fun w => H _ (hu w)
  obtain ⟨χ₂, a, b, c, -⟩ := tr_v (D₁.Z v) (D₂.Z v) χ e.1.symm e.2.symm
  exact ⟨h1, hu, χ₂, a h3, fun w i j => by rw [c]; exact h4 w i j⟩
end CyclicBaseChange.UnramifiedBlockEpsilon
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I
open AutomorphicRepresentationsGL RankinSelbergTheory
open ArchimedeanWhittakerTheory (ht IsPolynomiallyBounded Sect RightConvolution₃)
open SymplecticTransfer (rt)
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def rl {A : Type} [Zero A] (l : Fin n → A) (a : ℕ) : A := if h : a < n then l (Fin.rev ⟨a, h⟩) else 0
def prW (W : CP K → Fn n) (g : ArchimedeanGL₃ K n) : ℂ := ∏ w, W w (g.2 w)
def at1 (v : CP K) (x : Gc n) : ArchimedeanGL₃ K n := (1, Pi.mulSingle v x)
end
def ForallTotallyComplex (P : ∀ (K : Type) [Field K] [NumberField K], Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K], P K
def CoefB : Prop := ForallTotallyComplex fun K _ _ => ∀ (n : ℕ) (π : Cusp K (Fin n)) e u l z (ν : Measure (ArchimedeanGL₃ K n)) (b : Bool), 0 < n → π.Unitary →
  Ind π e u l z → ν.IsHaarMeasure → ∃ f w : ArchimedeanGL₃ K n → ℂ, Sect e l (u, z) f ∧ Continuous w ∧ IsPolynomiallyBounded w ∧ ArchimedeanWhittakerTheory.IsArchimedeanUnipotentEquivariant b w ∧ w ≠ 0 ∧ Fac b π w ∧
    ∀ κ : ArchimedeanGL₃ K n → ℂ, Measurable κ → (∀ r : ℕ, Integrable (fun x => ‖κ x‖ * ht x ^ r) ν) → RightConvolution₃ ν κ f = 0 → RightConvolution₃ ν κ w = 0
def FacOp : Prop := ForallTotallyComplex fun K _ _ => ∀ (n : ℕ) (π : Cusp K (Fin n)) (b : Bool), π.Unitary →
  (∀ w w' (c : ℂ), Fac b π w → Fac b π w' → Fac b π (c • w + w')) ∧ Fac b π 0 ∧ (∀ w x, Fac b π w → Fac b π (rt x w)) ∧
  ∀ w (v : CP K) (p : Fn n), Continuous p → Continuous w → Fac b π w →
    Fac b π fun g => ∫ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n, p k * w (g * at1 v k) ∂LocalHarmonicAnalysis.Lr.hm _
def WhittakerSumOfKFiniteProducts : Prop := ForallTotallyComplex fun K _ _ => ∀ (n : ℕ) (π : Cusp K (Fin n)) e u l z (b : Bool) α, 0 < n → π.Unitary → Ind π e u l z →
  (∀ w, Sm α (rl (z w)) n) → ∃ (r : ℕ) (W : Fin r → CP K → Fn n × Fn n), (∀ i w, W i w ∈ S b (rl (l w)) (rl (z w)) n) ∧
    (∑ i, prW fun w => (W i w).2) ≠ 0 ∧ Fac b π (∑ i, prW fun w => (W i w).2)
def Link : Prop := ForallTotallyComplex fun K _ _ => ∀ (n : ℕ) (π : Cusp K (Fin n)) e u l z (b : Bool) α, 0 < n → π.Unitary → Ind π e u l z →
  (∀ w, Sm α (rl (z w)) n) → ∀ W : CP K → Fn n × Fn n, (∀ w, W w ∈ S b (rl (l w)) (rl (z w)) n) → Fac b π (prW fun w => (W w).2)
def GlobalIntegralForTranslates : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsTotallyComplex k] (n m : ℕ) (h : m < n) (a : Cusp k (Fin n)) (π : Cusp k (Fin m))
  (f : ℂ → ℂ) (α α' : ℝ) (W : CP k → Fn n) (w : CP k → Fn m), 0 < m → a.Unitary → π.Unitary → IsFinitePartLFunction a π f → 0 ≤ α → 0 ≤ α' →
  (∀ v, ArchimedeanWhittakerTheory.GodementSections.WhittakerWithSharpGauge true α (W v) ∧ ArchimedeanWhittakerTheory.GodementSections.WhittakerWithSharpGauge false α' (w v)) → Fac true a (prW W) → Fac false π (prW w) →
  ∃ (I : (CP k → Gc n) → ℂ → ℂ) (c : ℂ) (C : ℝ) (r : ℕ), c ≠ 0 ∧ (∀ s, Measurable (I · s)) ∧ ∀ x, Differentiable ℂ (I x) ∧
    (∀ s : ℂ, ‖s‖ ≤ 2 → ‖I x s‖ ≤ C * (∏ v, hM (x v)) ^ r) ∧
    ∀ s : ℂ, α + α' < s.re → I x s = c * f s * ∏ v, PsiM h.le s (rt (x v) (W v)) (w v)
end CyclicBaseChange.I
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
def unramifiedPadding {m : ℕ} (u : ℕ → ℂ) (w : Fn m) (Φ : ∀ j, (Fin j → Fin (j + 1) → ℂ) → ℂ) : ∀ d, Fn (m + d)
  | 0 => w
  | d + 1 => God false (chC 0 (u d)) (unramifiedPadding u w Φ d) (Φ (m + d))
def PaddingLargeGaps : Prop := ∀ m d : ℕ, ∃ γ > (0 : ℝ), ∀ (α α' η : ℝ) (u : ℕ → ℂ) (W : Fn (m + d + 1)) (w : Fn m) (Φ : Tw ℂ), 0 ≤ α → 0 ≤ α' → 0 < η →
  α' + γ * η < (u 0).re → (∀ j, (u j).re + γ * η < (u (j + 1)).re) → WhittakerWithSharpGauge true α W → WhittakerWithSharpGauge false α' w →
  DifferentiableOn ℂ (fun s => AdjacentRankRankinSelbergIntegral s W (unramifiedPadding u w (fun j => Φ j) d)) {s | α + α' < s.re} ∧
  ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) (X : Y → Gc (m + d + 1)) (κ : Y → ℂ) (D H : Y → ℝ) (ρ' : ℝ), SFinite ν ∧
    Measurable X ∧ Measurable κ ∧ Measurable D ∧ Measurable H ∧ 0 ≤ ρ' ∧
    ρ' ≤ γ * (1 + α + α' + η + ∑ j ∈ Finset.range d, ‖u j‖) ∧ (∀ y, 0 < D y ∧ 1 ≤ H y ∧ hM (X y) ≤ H y) ∧
    (∀ s : ℂ, α + α' < s.re → s.re ≤ α + α' + η → AdjacentRankRankinSelbergIntegral s W (unramifiedPadding u w (fun j => Φ j) d) =
      ∫ y, κ y * (D y : ℂ) ^ s * PsiM (by omega) s (rt (X y) W) w ∂ν) ∧
    ∀ σ σ' : ℝ, α + α' < σ → σ ≤ α + α' + η → |σ' - (α + α')| ≤ η →
      ∫⁻ y, ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * SM' (by omega) σ (rt (X y) W) w ∂ν < ∞ ∧
      Integrable (fun y => ‖κ y‖ * D y ^ σ' * H y ^ (-ρ')) ν
def PaddingHolomorphy : Prop := ∀ (m d : ℕ) (α α' R : ℝ) (u v : ℕ → ℂ) (W : Fn (m + d + 1)) (w : Fn m) (Φ : Tw ℂ), 0 ≤ α → 0 ≤ α' →
  WhittakerWithSharpGauge true α W → WhittakerWithSharpGauge false α' w → ∃ x : ℝ, (∀ s : ℂ, x < s.re →
    DifferentiableOn ℂ (fun τ : ℂ => AdjacentRankRankinSelbergIntegral s W (unramifiedPadding (fun j => u j + τ * v j) w (fun j => Φ j) d)) (Metric.ball 0 R)) ∧
    (∀ τ ∈ Metric.ball (0 : ℂ) R, DifferentiableOn ℂ (fun s => AdjacentRankRankinSelbergIntegral s W (unramifiedPadding (fun j => u j + τ * v j) w (fun j => Φ j) d)) {s | x < s.re}) ∧
    ∃ C : ℝ, ∀ τ ∈ Metric.ball (0 : ℂ) R, ∀ s : ℂ, x < s.re → s.re < x + 2 →
      ‖AdjacentRankRankinSelbergIntegral s W (unramifiedPadding (fun j => u j + τ * v j) w (fun j => Φ j) d)‖ ≤ C
def HartogsExtension₃ : Prop := ∀ (F : ℂ → ℂ → ℂ) (s₁ : ℂ) (R r C : ℝ), 0 < r → r ≤ R →
  (∀ s ∈ Metric.ball s₁ 1, DifferentiableOn ℂ (F s) (Metric.ball 0 R)) →
  (∀ τ ∈ Metric.ball (0 : ℂ) R, DifferentiableOn ℂ (F · τ) (Metric.ball s₁ 1) ∧ ∀ s ∈ Metric.ball s₁ 1, ‖F s τ‖ ≤ C) →
  (∀ τ ∈ Metric.ball (0 : ℂ) r, ∃ g, Differentiable ℂ g ∧ ∀ s ∈ Metric.ball s₁ 1, g s = F s τ) →
  ∃ G : ℂ → ℂ → ℂ, (∀ s, DifferentiableOn ℂ (G s) (Metric.ball 0 R)) ∧
    ∀ τ ∈ Metric.ball (0 : ℂ) R, Differentiable ℂ (G · τ) ∧ ∀ s ∈ Metric.ball s₁ 1, G s τ = F s τ
def ThreeCirclesContinuation : Prop := ∀ c : ℝ, ∃ R : ℝ, ∀ r : ℕ, ∃ η₀ : ℝ, ∀ η ≥ η₀, ∀ x ρ' : ℝ, 0 ≤ ρ' → ρ' ≤ c * (1 + η) → ∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) (κ : Y → ℂ) (D H : Y → ℝ)
  (I : Y → ℂ → ℂ) (B : ℝ → Y → ℝ≥0∞) (C : ℝ), Measurable κ → Measurable D → Measurable H → (∀ σ, Measurable (B σ)) →
  (∀ s, Measurable (I · s)) → (∀ y, 0 < D y ∧ 1 ≤ H y ∧ Differentiable ℂ (I y) ∧ (∀ s : ℂ, ‖s - (x + 1)‖ ≤ R → ‖I y s‖ ≤ C * H y ^ r) ∧
    ∀ s : ℂ, ‖s - (x + 1)‖ ≤ 1 / 2 → ‖I y s‖ₑ ≤ B (x + 1 / 2) y + B (x + 3 / 2) y) →
  (∀ σ σ' : ℝ, x < σ → σ ≤ x + η → |σ' - x| ≤ η → ∫⁻ y, ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * B σ y ∂ν < ∞ ∧
    Integrable (fun y => ‖κ y‖ * D y ^ σ' * H y ^ (-ρ')) ν) →
  DifferentiableOn ℂ (fun s => ∫ y, κ y * (D y : ℂ) ^ s * I y s ∂ν) (Metric.ball (x + 1 : ℂ) 2) ∧
    ∀ s ∈ Metric.ball (x + 1 : ℂ) 2, Integrable (fun y => κ y * (D y : ℂ) ^ s * I y s) ν
open RankinSelbergTheory in
def GlobalIntegralDiscBound : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsTotallyComplex k] (n m : ℕ) (h : m < n) (a : Cusp k (Fin n)) (π : Cusp k (Fin m))
  (f : ℂ → ℂ) (α α' : ℝ) (W : CP k → Fn n) (w : CP k → Fn m), 0 < m → a.Unitary → π.Unitary → IsFinitePartLFunction a π f → 0 ≤ α → 0 ≤ α' →
  (∀ v, ArchimedeanWhittakerTheory.GodementSections.WhittakerWithSharpGauge true α (W v) ∧ ArchimedeanWhittakerTheory.GodementSections.WhittakerWithSharpGauge false α' (w v)) → Fac true a (prW W) → Fac false π (prW w) →
  ∃ (I : (CP k → Gc n) → ℂ → ℂ) (c : ℂ), c ≠ 0 ∧ (∀ s, Measurable (I · s)) ∧
    (∀ R : ℝ, ∃ (C : ℝ) (r : ℕ), ∀ x (s : ℂ), ‖s‖ ≤ R → ‖I x s‖ ≤ C * (∏ v, hM (x v)) ^ r) ∧ ∀ x, Differentiable ℂ (I x) ∧
    ∀ s : ℂ, α + α' < s.re → I x s = c * f s * ∏ v, PsiM h.le s (rt (x v) (W v)) (w v)
open RankinSelbergTheory in
def GlobalIntegralEqualRank : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsTotallyComplex k] (n : ℕ) (a π : Cusp k (Fin n))
  (f : ℂ → ℂ) (α α' : ℝ) (W w : CP k → Fn n) (Θ : CP k → SchwartzMap (Fin n → ℂ) ℂ), 0 < n → a.Unitary → π.Unitary → IsFinitePartLFunction a π f →
  0 ≤ α → 0 ≤ α' → (∀ v, ArchimedeanWhittakerTheory.GodementSections.WhittakerWithSharpGauge true α (W v) ∧ ArchimedeanWhittakerTheory.GodementSections.WhittakerWithSharpGauge false α' (w v)) → Fac true a (prW W) → Fac false π (prW w) →
  ∃ (I : ℂ → ℂ) (c : ℂ), c ≠ 0 ∧ DifferentiableOn ℂ I {s | 0 < s.re ∧ s.re < 1} ∧
    ∀ s : ℂ, α + α' < s.re → s.re < 1 → I s = c * f s * ∏ v, EqualRankRankinSelbergIntegral s (W v) (w v) (Θ v)
end CyclicBaseChange.I
end
end
section
open Matrix MeasureTheory Filter Topology Set
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I.OnePlacePolynomialBounds
theorem interp {X : Type} (U : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ U] :
    ∃ (s : ℕ) (x : Fin s → X) (e : Fin s → X → ℂ), (∀ i, e i ∈ U) ∧ ∀ u ∈ U, u = ∑ i, u (x i) • e i := by
  let ev : X → Module.Dual ℂ U := fun x => (LinearMap.proj x : (X → ℂ) →ₗ[ℂ] ℂ).comp U.subtype
  have hs : (⊤ : Submodule ℂ (Module.Dual ℂ U)) ≤ Submodule.span ℂ (range ev) := by
    have h := Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (range ev))
    have h0 : (Submodule.span ℂ (range ev)).dualCoannihilator = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      rw [Submodule.mem_dualCoannihilator] at hu
      refine Subtype.ext (funext fun x => ?_)
      exact hu (ev x) (Submodule.subset_span ⟨x, rfl⟩)
    rw [h0, Submodule.dualAnnihilator_bot] at h
    exact h.le
  let b0 := Module.Basis.ofSpan hs
  have : Finite _ := Module.Finite.finite_basis b0
  let b := b0.reindex (Finite.equivFin _)
  have hb : ∀ i, ∃ x, ev x = b i := fun i => by
    rw [show b i = b0 ((Finite.equivFin _).symm i) from Module.Basis.reindex_apply _ _ _]
    exact Module.Basis.ofSpan_subset hs ⟨_, rfl⟩
  choose x hx using hb
  let E := Module.evalEquiv ℂ U
  refine ⟨_, x, fun i => (E.symm (b.dualBasis i) : U), fun i => Subtype.property _, fun u hu => ?_⟩
  have h1 := (b.dualBasis.sum_repr (E ⟨u, hu⟩)).symm
  simp only [Module.Basis.dualBasis_repr] at h1
  have h2 : (⟨u, hu⟩ : U) = ∑ i, (E ⟨u, hu⟩) (b i) • E.symm (b.dualBasis i) := by
    apply E.injective
    rw [map_sum]
    simp only [map_smul, LinearEquiv.apply_symm_apply]
    exact h1
  have h3 := congrArg (Subtype.val) h2
  rw [Submodule.coe_sum] at h3
  simp only [Submodule.coe_smul] at h3
  refine h3.trans (Finset.sum_congr rfl fun i _ => ?_)
  congr 1
  rw [← hx]
  rfl
variable {P X : Type} [DecidableEq P]
def gen (U : P → Submodule ℂ (X → ℂ)) (T : Finset P) : Set ((P → X) → ℂ) :=
  {G | ∃ e : P → X → ℂ, (∀ v ∈ T, e v ∈ U v) ∧ G = fun g => ∏ v ∈ T, e v (g v)}
theorem tens [Nonempty X] (U : P → Submodule ℂ (X → ℂ)) [∀ v, FiniteDimensional ℂ (U v)] (T : Finset P) :
    ∀ F : (P → X) → ℂ, (∀ v ∈ T, ∀ g, (fun y => F (Function.update g v y)) ∈ U v) →
      (∀ g g', (∀ v ∈ T, g v = g' v) → F g = F g') → F ∈ Submodule.span ℂ (gen U T) := by
  induction T using Finset.induction_on with
  | empty =>
    intro F _ h
    have g0 : P → X := fun _ => Classical.arbitrary X
    have : F = F g0 • (fun _ => (1 : ℂ)) := funext fun g => by
      simpa using h g g0 (by simp)
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun _ _ => 0, by simp, by simp⟩)
  | insert v T hv ih =>
    intro F h1 h2
    obtain ⟨s, x, e, he, hu⟩ := interp (U v)
    have dec : F = ∑ j, (fun g => F (Function.update g v (x j)) * e j (g v)) := funext fun g => by
      have := congrFun (hu _ (h1 v (Finset.mem_insert_self _ _) g)) (g v)
      simp only [Function.update_eq_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      exact this
    rw [dec]
    refine Submodule.sum_mem _ fun j _ => ?_
    have m := ih (fun g => F (Function.update g v (x j))) (fun u hu g => ?_) (fun g g' hg => h2 _ _ fun u hu => ?_)
    · let M : ((P → X) → ℂ) →ₗ[ℂ] ((P → X) → ℂ) :=
        { toFun := fun G g => G g * e j (g v)
          map_add' := fun a b => funext fun g => add_mul _ _ _
          map_smul' := fun c a => funext fun g => by simp [mul_assoc] }
      have : Submodule.span ℂ (gen U T) ≤ (Submodule.span ℂ (gen U (insert v T))).comap M := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨a, ha, rfl⟩
        refine Submodule.subset_span ⟨Function.update a v (e j), fun u hu => ?_, funext fun g => ?_⟩
        · by_cases c : u = v
          · subst c; simpa using he j
          · rw [Function.update_of_ne c]; exact ha u ((Finset.mem_insert.1 hu).resolve_left c)
        · show (∏ u ∈ T, a u (g u)) * e j (g v) = _
          rw [Finset.prod_insert hv, Function.update_self, mul_comm]
          congr 1
          exact Finset.prod_congr rfl fun u hu => by
            have c : u ≠ v := ne_of_mem_of_not_mem hu hv
            rw [Function.update_of_ne c]
      exact this m
    · have c : u ≠ v := ne_of_mem_of_not_mem hu hv
      have := h1 u (Finset.mem_insert_of_mem hu) (Function.update g v (x j))
      refine (congrArg (· ∈ U u) (funext fun y => ?_)).mp this
      rw [Function.update_comm c]
    · by_cases c : u = v
      · subst c; simp
      · rw [Function.update_of_ne c, Function.update_of_ne c]
        exact hg u ((Finset.mem_insert.1 hu).resolve_left c)
theorem tens' [Fintype P] [Nonempty P] [Nonempty X] (U : P → Submodule ℂ (X → ℂ)) [∀ v, FiniteDimensional ℂ (U v)]
    (F : (P → X) → ℂ) (h : ∀ v g, (fun y => F (Function.update g v y)) ∈ U v) :
    ∃ (r : ℕ) (e : Fin r → P → X → ℂ), (∀ i v, e i v ∈ U v) ∧ ∀ g, F g = ∑ i, ∏ v, e i v (g v) := by
  have m := tens U Finset.univ F (fun v _ g => h v g) (fun g g' hg => by
    rw [funext fun v => hg v (Finset.mem_univ v)])
  obtain ⟨r, c, G, hG⟩ := Submodule.mem_span_set'.1 m
  have hg := fun i => (G i).2
  choose a ha ea using hg
  have v0 : P := Classical.arbitrary P
  refine ⟨r, fun i => Function.update (a i) v0 (c i • a i v0), fun i v => ?_, fun g => ?_⟩
  · show Function.update (a i) v0 (c i • a i v0) v ∈ U v
    by_cases q : v = v0
    · subst q; simpa using Submodule.smul_mem _ (c i) (ha i v (Finset.mem_univ v))
    · rw [Function.update_of_ne q]; exact ha i v (Finset.mem_univ v)
  · rw [← hG, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, ea i, smul_eq_mul]
    show c i * ∏ v, a i v (g v) = ∏ v, Function.update (a i) v0 (c i • a i v0) v (g v)
    rw [← Finset.mul_prod_erase Finset.univ (fun v => a i v (g v)) (Finset.mem_univ v0),
      ← Finset.mul_prod_erase Finset.univ (fun v => Function.update (a i) v0 (c i • a i v0) v (g v)) (Finset.mem_univ v0)]
    simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
theorem fst_mem {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] (M : Submodule ℂ (A × B))
    (s : Set A) (h : ∀ a ∈ s, ∃ b, (a, b) ∈ M) : ∀ a ∈ Submodule.span ℂ s, ∃ b, (a, b) ∈ M := by
  have : Submodule.span ℂ s ≤ M.map (LinearMap.fst ℂ A B) := Submodule.span_le.2 fun a ha => by
    obtain ⟨b, hb⟩ := h a ha
    exact ⟨(a, b), hb, rfl⟩
  intro a ha
  obtain ⟨⟨a', b⟩, hm, rfl⟩ := this ha
  exact ⟨b, hm⟩
end CyclicBaseChange.I.OnePlacePolynomialBounds
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I
namespace ConvolvedKernels
open AutomorphicRepresentationsGL RankinSelbergTheory
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable (Sv : CP K → Submodule ℂ (Fn n × Fn n))
def PartialProductGenerators (T : Finset (CP K)) (A : CP K → Fn n × Fn n) : Set (ArchimedeanGL₃ K n → ℂ) :=
  {x | ∃ B : CP K → Fn n × Fn n, (∀ w, B w ∈ Sv w) ∧ (∀ w ∈ T, B w = A w) ∧ x = prW fun w => (B w).2}
def ComplementaryFactorProducts (v : CP K) (T : Finset (CP K)) (A : CP K → Fn n × Fn n) : Set (ArchimedeanGL₃ K n → ℂ) :=
  {x | ∃ B : CP K → Fn n × Fn n, (∀ w, B w ∈ Sv w) ∧ (∀ w ∈ T, B w = A w) ∧
    x = fun g => ∏ w ∈ Finset.univ.erase v, (B w).2 (g.2 w)}
variable {Sv}
theorem placeProduct_eq_mul_prod_erase (v : CP K) (W : CP K → Fn n) (g : ArchimedeanGL₃ K n) :
    prW W g = W v (g.2 v) * ∏ w ∈ Finset.univ.erase v, W w (g.2 w) :=
  (Finset.mul_prod_erase _ (fun w => W w (g.2 w)) (Finset.mem_univ v)).symm
theorem mul_single_snd_apply_self (v : CP K) (g : ArchimedeanGL₃ K n) (y : Gc n) : (g * at1 v y).2 v = g.2 v * y := by simp [at1]
theorem mul_single_snd_apply_of_ne {v w : CP K} (h : w ≠ v) (g : ArchimedeanGL₃ K n) (y : Gc n) : (g * at1 v y).2 w = g.2 w := by
  simp [at1, Pi.mulSingle_eq_of_ne h]
theorem inv_span {v : CP K} {T A} {R : ArchimedeanGL₃ K n → ℂ} (hR : R ∈ Submodule.span ℂ (ComplementaryFactorProducts Sv v T A)) (g : ArchimedeanGL₃ K n) (y : Gc n) :
    R (g * at1 v y) = R g := by
  induction hR using Submodule.span_induction with
  | mem x h =>
    obtain ⟨B, -, -, rfl⟩ := h
    exact Finset.prod_congr rfl fun w hw => by rw [mul_single_snd_apply_of_ne (Finset.ne_of_mem_erase hw)]
  | zero => rfl
  | add x y _ _ hx hy => simp only [Pi.add_apply, hx, hy]
  | smul a x _ hx => simp only [Pi.smul_apply, hx]
theorem cont_span (hc : ∀ w, ∀ u ∈ Sv w, Continuous u.2) {T A} {x : ArchimedeanGL₃ K n → ℂ} (hx : x ∈ Submodule.span ℂ (PartialProductGenerators Sv T A)) :
    Continuous x := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨B, hB, -, rfl⟩ := h
    exact continuous_finsetProd _ fun w _ => (hc w _ (hB w)).comp ((continuous_apply w).comp continuous_snd)
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact continuous_const.mul hx
def BasisTensorSum {ι : Type} {v : CP K} (b : Module.Basis ι ℂ (Sv v)) : (ι →₀ (ArchimedeanGL₃ K n → ℂ)) →ₗ[ℂ] (ArchimedeanGL₃ K n → ℂ) :=
  Finsupp.lsum ℂ fun i => LinearMap.mulLeft ℂ (fun g : ArchimedeanGL₃ K n => (b i).1.2 (g.2 v))
theorem dec {ι : Type} {v : CP K} (b : Module.Basis ι ℂ (Sv v)) {T A} {x : ArchimedeanGL₃ K n → ℂ} (hv : v ∉ T)
    (hx : x ∈ Submodule.span ℂ (PartialProductGenerators Sv T A)) :
    ∃ c : ι →₀ (ArchimedeanGL₃ K n → ℂ), (∀ i, c i ∈ Submodule.span ℂ (ComplementaryFactorProducts Sv v T A)) ∧ x = BasisTensorSum b c := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨B, hB, hT, rfl⟩ := h
    set y : Sv v := ⟨B v, hB v⟩ with hy
    set R₀ : ArchimedeanGL₃ K n → ℂ := fun g => ∏ w ∈ Finset.univ.erase v, (B w).2 (g.2 w) with hR₀
    have m₀ : R₀ ∈ Submodule.span ℂ (ComplementaryFactorProducts Sv v T A) := Submodule.subset_span ⟨B, hB, hT, rfl⟩
    refine ⟨(b.repr y).mapRange (fun a => a • R₀) (zero_smul ℂ R₀), fun i => ?_, ?_⟩
    · rw [Finsupp.mapRange_apply]; exact Submodule.smul_mem _ _ m₀
    have e : ((b.repr y).sum fun i a => a • (b i).1.2) = (B v).2 := by
      have := congrArg ((LinearMap.snd ℂ (Fn n) (Fn n)).comp (Sv v).subtype) (b.linearCombination_repr y)
      rw [Finsupp.linearCombination_apply, map_finsuppSum] at this
      simp only [map_smul, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.snd_apply] at this
      exact this
    funext g
    rw [placeProduct_eq_mul_prod_erase v, ← e, BasisTensorSum, Finsupp.lsum_apply, Finsupp.sum_mapRange_index (by simp)]
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, LinearMap.mulLeft_apply, Pi.mul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, c1, rfl⟩ := hx
    obtain ⟨d, d1, rfl⟩ := hy
    exact ⟨c + d, fun i => by simpa using Submodule.add_mem _ (c1 i) (d1 i), (map_add _ _ _).symm⟩
  | smul a x _ hx =>
    obtain ⟨c, c1, rfl⟩ := hx
    exact ⟨a • c, fun i => by simpa using Submodule.smul_mem _ a (c1 i), (map_smul _ _ _).symm⟩
theorem exists_linearIndependent_tensor_decomposition {v : CP K} {T A} {x : ArchimedeanGL₃ K n → ℂ} (hv : v ∉ T) (hx : x ∈ Submodule.span ℂ (PartialProductGenerators Sv T A)) (x0 : x ≠ 0) :
    ∃ (r : ℕ) (u : Fin r → Fn n × Fn n) (R : Fin r → ArchimedeanGL₃ K n → ℂ) (j₀ : Fin r), LinearIndependent ℂ u ∧ (∀ j, u j ∈ Sv v) ∧
      (∀ j, R j ∈ Submodule.span ℂ (ComplementaryFactorProducts Sv v T A)) ∧ R j₀ ≠ 0 ∧ ∀ g, x g = ∑ j, (u j).2 (g.2 v) * R j g := by
  let b := Module.Basis.ofVectorSpace ℂ (Sv v)
  obtain ⟨c, c1, rfl⟩ := dec b hv hx
  have : c ≠ 0 := fun h => x0 (by rw [h, map_zero])
  obtain ⟨i₀, hi⟩ := Finsupp.ne_iff.1 this
  have mi : i₀ ∈ c.support := Finsupp.mem_support_iff.2 hi
  let e := c.support.equivFin
  refine ⟨c.support.card, fun j => (b (e.symm j).1).1, fun j => c (e.symm j).1, e ⟨i₀, mi⟩, ?_, fun j => (b _).2,
    fun j => c1 _, by simpa using hi, fun g => ?_⟩
  · have := (b.linearIndependent.comp (fun j => (e.symm j).1)
      (Subtype.val_injective.comp e.symm.injective)).map' (Sv v).subtype (Submodule.ker_subtype _)
    exact this
  · rw [e.symm.sum_comp (fun i : c.support => (b i.1).1.2 (g.2 v) * c i.1 g), Finset.sum_coe_sort c.support
      (fun i => (b i).1.2 (g.2 v) * c i g), BasisTensorSum, Finsupp.lsum_apply]
    simp [Finsupp.sum, Finset.sum_apply]
theorem op_eval {v : CP K} {r q : ℕ} {u v' : Fin r → Fn n × Fn n} {R : Fin r → ArchimedeanGL₃ K n → ℂ} {x : ArchimedeanGL₃ K n → ℂ}
    (hx : ∀ g, x g = ∑ j, (u j).2 (g.2 v) * R j g) (hR : ∀ j g y, R j (g * at1 v y) = R j g)
    (hu : ∀ j, Continuous (u j).2) {p : Fn n} (hp : Continuous p) {c : Fin q → ℂ} {xx : Fin q → Gc n}
    (hv : ∀ i, (v' i).2 = ∑ j, c j • av p (rt (xx j) (u i).2)) (g : ArchimedeanGL₃ K n) :
    ∑ j, c j * ∫ k : MaximalCompactGL ℂ n, p k * rt (at1 v (xx j) : ArchimedeanGL₃ K n) x (g * at1 v k) ∂hm _ = ∑ i, (v' i).2 (g.2 v) * R i g := by
  have e : ∀ j, ∫ k : MaximalCompactGL ℂ n, p k * rt (at1 v (xx j) : ArchimedeanGL₃ K n) x (g * at1 v k) ∂hm _ =
      ∑ i, R i g * ∫ k : MaximalCompactGL ℂ n, p k * (u i).2 (g.2 v * k * xx j) ∂hm _ := fun j => by
    have e1 : ∀ k : MaximalCompactGL ℂ n, p k * rt (at1 v (xx j) : ArchimedeanGL₃ K n) x (g * at1 v k) =
        ∑ i, R i g * (p k * (u i).2 (g.2 v * k * xx j)) := fun k => by
      simp only [SymplecticTransfer.rt]
      rw [hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hR, hR, mul_single_snd_apply_self, mul_single_snd_apply_self]; ring
    simp only [e1]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · intro i _
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      exact continuous_const.mul ((hp.comp continuous_subtype_val).mul ((hu i).comp
        ((continuous_const.mul continuous_subtype_val).mul continuous_const)))
  rw [Finset.sum_congr rfl fun j _ => by rw [e j]]
  simp only [hv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, av, SymplecticTransfer.rt, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
variable {F : (ArchimedeanGL₃ K n → ℂ) → Prop}
theorem F_sum (hF0 : F 0) (hFa : ∀ w w' (c : ℂ), F w → F w' → F (c • w + w')) {q : ℕ} (c : Fin q → ℂ)
    (W : Fin q → ArchimedeanGL₃ K n → ℂ) (h : ∀ j, F (W j)) : F fun g => ∑ j, c j * W j g := by
  have : ∀ s : Finset (Fin q), F fun g => ∑ j ∈ s, c j * W j g := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa [Pi.zero_def] using hF0
    | insert a s ha ih =>
      convert hFa _ _ (c a) (h a) ih using 1
      funext g
      simp [Finset.sum_insert ha]
  exact this _
theorem step (hc : ∀ w, ∀ u ∈ Sv w, Continuous u.2)
    (hI : ∀ w (r : ℕ) (u v' : Fin r → Fn n × Fn n), LinearIndependent ℂ u → (∀ i, u i ∈ Sv w ∧ v' i ∈ Sv w) →
      ∃ (p : Fn n) (d q : ℕ) (c : Fin q → ℂ) (x : Fin q → Gc n), PK d p ∧ Continuous p ∧
        ∀ i, (v' i).2 = ∑ j, c j • av p (rt (x j) (u i).2))
    (hF0 : F 0) (hFa : ∀ w w' (c : ℂ), F w → F w' → F (c • w + w')) (hFr : ∀ w x, F w → F (rt x w))
    (hFv : ∀ w (v : CP K) (p : Fn n), Continuous p → Continuous w → F w →
      F fun g => ∫ k : MaximalCompactGL ℂ n, p k * w (g * at1 v k) ∂hm _)
    {T : Finset (CP K)} {v : CP K} (hv : v ∉ T) {A : CP K → Fn n × Fn n} (hA : ∀ w, A w ∈ Sv w) (hAv : (A v).2 ≠ 0)
    (h : ∃ x ∈ Submodule.span ℂ (PartialProductGenerators Sv T A), x ≠ 0 ∧ F x) :
    ∃ x ∈ Submodule.span ℂ (PartialProductGenerators Sv (insert v T) A), x ≠ 0 ∧ F x := by
  obtain ⟨x, hx, x0, Fx⟩ := h
  have cx := cont_span hc hx
  obtain ⟨r, u, R, j₀, li, um, Rm, R0, hxe⟩ := exists_linearIndependent_tensor_decomposition hv hx x0
  obtain ⟨p, d, q, c, xx, -, hp, hop⟩ := hI v r u (fun j => if j = j₀ then A v else 0) li fun i =>
    ⟨um i, by split_ifs; exacts [hA v, Submodule.zero_mem _]⟩
  have ev := op_eval (x := x) hxe (fun j g y => inv_span (Rm j) g y) (fun j => hc v _ (um j)) hp hop
  refine ⟨fun g => (A v).2 (g.2 v) * R j₀ g, ?_, ?_, ?_⟩
  · have : ∀ R' ∈ Submodule.span ℂ (ComplementaryFactorProducts Sv v T A), (fun g : ArchimedeanGL₃ K n => (A v).2 (g.2 v) * R' g) ∈
        Submodule.span ℂ (PartialProductGenerators Sv (insert v T) A) := fun R' hR' => by
      induction hR' using Submodule.span_induction with
      | mem y h =>
        obtain ⟨B, hB, hT, rfl⟩ := h
        refine Submodule.subset_span ⟨Function.update B v (A v), fun w => ?_, fun w hw => ?_, funext fun g => ?_⟩
        · by_cases e : w = v
          · subst e; simpa using hA w
          · simpa [Function.update_of_ne e] using hB w
        · by_cases e : w = v
          · subst e; simp
          · simpa [Function.update_of_ne e] using hT w ((Finset.mem_insert.1 hw).resolve_left e)
        · rw [placeProduct_eq_mul_prod_erase v]
          simp only [Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun w hw => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
      | zero =>
        convert Submodule.zero_mem (Submodule.span ℂ (PartialProductGenerators Sv (insert v T) A)) using 1
        funext g; simp
      | add a b _ _ ha hb =>
        convert Submodule.add_mem _ ha hb using 1
        funext g; simp [mul_add]
      | smul a b _ hb =>
        convert Submodule.smul_mem _ a hb using 1
        funext g; simp [mul_left_comm]
    exact this _ (Rm j₀)
  · obtain ⟨h₁, e₁⟩ := Function.ne_iff.1 hAv
    obtain ⟨g₀, e₂⟩ := Function.ne_iff.1 R0
    intro z
    have := congrFun z (g₀ * at1 v ((g₀.2 v)⁻¹ * h₁))
    simp only [mul_single_snd_apply_self, inv_span (Rm j₀), mul_inv_cancel_left, Pi.zero_apply, mul_eq_zero] at this
    exact this.elim e₁ e₂
  · have cr : ∀ j, Continuous (rt (at1 v (xx j) : ArchimedeanGL₃ K n) x) := fun j => by
      show Continuous fun g => x (g * at1 v (xx j))
      exact cx.comp (continuous_mul_const _)
    have hW : ∀ j, F fun g => ∫ k : MaximalCompactGL ℂ n, p k * rt (at1 v (xx j) : ArchimedeanGL₃ K n) x (g * at1 v k) ∂hm _ := fun j =>
      hFv (rt (at1 v (xx j) : ArchimedeanGL₃ K n) x) v p hp (cr j) (hFr x _ Fx)
    have := F_sum hF0 hFa c _ hW
    convert this using 1
    funext g
    rw [ev, Finset.sum_eq_single j₀ (fun j _ hj => by simp [hj]) (by simp)]
    simp
theorem pure_all (hc : ∀ w, ∀ u ∈ Sv w, Continuous u.2)
    (hI : ∀ w (r : ℕ) (u v' : Fin r → Fn n × Fn n), LinearIndependent ℂ u → (∀ i, u i ∈ Sv w ∧ v' i ∈ Sv w) →
      ∃ (p : Fn n) (d q : ℕ) (c : Fin q → ℂ) (x : Fin q → Gc n), PK d p ∧ Continuous p ∧
        ∀ i, (v' i).2 = ∑ j, c j • av p (rt (x j) (u i).2))
    (hF0 : F 0) (hFa : ∀ w w' (c : ℂ), F w → F w' → F (c • w + w')) (hFr : ∀ w x, F w → F (rt x w))
    (hFv : ∀ w (v : CP K) (p : Fn n), Continuous p → Continuous w → F w →
      F fun g => ∫ k : MaximalCompactGL ℂ n, p k * w (g * at1 v k) ∂hm _)
    {A : CP K → Fn n × Fn n} (hA : ∀ w, A w ∈ Sv w) (h0 : ∃ x ∈ Submodule.span ℂ (PartialProductGenerators Sv ∅ A), x ≠ 0 ∧ F x) :
    F (prW fun w => (A w).2) := by
  by_cases hz : ∃ w, (A w).2 = 0
  · obtain ⟨w, hw⟩ := hz
    convert hF0 using 1
    funext g
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by show (A w).2 (g.2 w) = 0; rw [hw]; rfl)
  push Not at hz
  have all : ∀ T : Finset (CP K), ∃ x ∈ Submodule.span ℂ (PartialProductGenerators Sv T A), x ≠ 0 ∧ F x := fun T => by
    induction T using Finset.induction_on with
    | empty => exact h0
    | insert v T hv ih => exact step hc hI hF0 hFa hFr hFv hv hA (hz v) ih
  obtain ⟨x, hx, x0, Fx⟩ := all Finset.univ
  have e : PartialProductGenerators Sv Finset.univ A ⊆ {prW fun w => (A w).2} := by
    rintro _ ⟨B, -, hB, rfl⟩
    have : B = A := funext fun w => hB w (Finset.mem_univ w)
    simp [this]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (Submodule.span_mono e hx)
  have c0 : c ≠ 0 := fun h => x0 (by simp [h])
  convert hFa _ 0 c⁻¹ Fx hF0 using 1
  rw [add_zero, smul_smul, inv_mul_cancel₀ c0, one_smul]
theorem linkP (hF : FacOp) (hS : SB) (hI : Irr) (h1 : WhittakerSumOfKFiniteProducts) : Link := by
  intro K _ _ _ n π e u l z b α hn hu hInd hα W hW
  obtain ⟨f1, f2, f3, f4⟩ := hF K n π b hu
  obtain ⟨r, V, V1, V2, V3⟩ := h1 K n π e u l z b α hn hu hInd hα
  refine pure_all (Sv := fun w => S b (rl (l w)) (rl (z w)) n) (F := RankinSelbergTheory.Fac b π)
    (fun w x hx => ((hS b _ _ α n (hα w) x hx).2.1).cont)
    (fun w r u v' a c => (hI b _ _ α n (hα w)).2.2.2.2.2 r u v' a c) f2 f1 (fun w x h => f3 w x h)
    (fun w v p a c d => f4 w v p a c d) hW ⟨_, Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨V i, V1 i, by simp, rfl⟩, V2, V3⟩
end ConvolvedKernels
end CyclicBaseChange.I
end
end
section
noncomputable section
namespace CyclicBaseChange.I

theorem har : HartogsExtension₃ := ThreeCirclesHartogs.hartogs_entire_extension

theorem tCG : ThreeCirclesContinuation := ThreeCirclesHartogs.auxiliary_statement

end CyclicBaseChange.I
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I
namespace ConvolvedKernels
open AutomorphicRepresentationsGL RankinSelbergTheory RankinSelbergTheory.A1 RankinSelbergTheory.S1
open ArchimedeanWhittakerTheory (ht IsPolynomiallyBounded Sect RightConvolution₃)
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem continuous_single_compact (v : CP K) : Continuous fun k : MaximalCompactGL ℂ n => (at1 v k.1 : ArchimedeanGL₃ K n) := by
  unfold at1
  refine continuous_const.prodMk (continuous_pi fun w => ?_)
  by_cases h : w = v
  · subst h; simpa using continuous_subtype_val
  · simpa [Pi.mulSingle_eq_of_ne h] using continuous_const
theorem fam_k (v : CP K) {p : Fn n} (hp : Continuous p) {φ : G K n → ℂ} (h : IsSmoothBoundedCuspidal φ) :
    Fam (hm (MaximalCompactGL ℂ n)) fun k g => p k.1 * φ (g * ((at1 v k.1 : ArchimedeanGL₃ K n), 1)) := by
  have hk := continuous_single_compact (K := K) (n := n) v
  obtain ⟨U, hU, hf⟩ := h.lev
  have pc : Continuous fun k : MaximalCompactGL ℂ n => p k.1 := hp.comp continuous_subtype_val
  refine ⟨?_, fun x => isBoundedCuspidal_rightTranslate h.toCu _ _, fun x => ?_, ⟨U, hU, fun x => fix_archimedean_rightTranslate hf _ _⟩, fun k => ?_⟩
  · exact (pc.comp continuous_fst).mul (h.cont.comp (continuous_snd.mul
      ((hk.comp continuous_fst).prodMk continuous_const)))
  · exact smoothFunction_const_mul (smoothFunction_rightTranslate h.sm _) _
  · obtain ⟨B, hB⟩ := h.bd k
    refine ⟨fun x => B * (‖p x.1‖ * ConjugationBound (at1 v x.1 : ArchimedeanGL₃ K n) ^ k), ?_, fun x => ?_⟩
    · exact (Continuous.integrable_of_hasCompactSupport (continuous_const.mul (pc.norm.mul
        ((continuous_Dc₂.comp hk).pow k))) (HasCompactSupport.of_compactSpace _))
    · exact RightDerivativesBounded.mono (sem_const_mul (smoothFunction_rightTranslate h.sm _) (rightDerivativesBounded_rightTranslate h.sm hB _) (p x.1)) le_rfl (le_of_eq (by simp only [ConjugationBound]; ring))
theorem whittaker_closed_integral_compact {b : Bool} {π : Cusp K (Fin n)} (v : CP K) {p : Fn n} (hp : Continuous p) {w : ArchimedeanGL₃ K n → ℂ} (h : Fac b π w) :
    Fac b π fun g => ∫ k : MaximalCompactGL ℂ n, p k * w (g * at1 v k) ∂hm _ := fun W hW => by
  obtain ⟨φ, m, s, e⟩ := h W hW
  have F := fam_k v hp s
  refine ⟨_, F.mem π fun x => rightTranslate_mem_cusp π m _ _, F.sc, funext fun g => ?_⟩
  rw [F.wk (L2.ps_χb b)]
  simp only [partialWhittakerCoefficient_mul_rightTranslate, e, RankinSelbergTheory.pW, Prod.fst_mul, Prod.snd_mul, mul_one, ← mul_assoc]
  rw [integral_mul_const]
theorem whittaker_closed_rightTranslate {b : Bool} {π : Cusp K (Fin n)} (x : ArchimedeanGL₃ K n) {w : ArchimedeanGL₃ K n → ℂ} (h : Fac b π w) : Fac b π (rt x w) := fun W hW => by
  obtain ⟨φ, m, s, e⟩ := h W hW
  refine ⟨fun g => 1 * φ (g * (x, 1)), rightTranslate_mem_cusp π m 1 _, ?_, funext fun g => ?_⟩
  · rw [← rightTranslate_eq_one_mul]; exact smoothCusp_archimedean_rightTranslate s x
  · rw [partialWhittakerCoefficient_mul_rightTranslate, e]
    simp [RankinSelbergTheory.pW, SymplecticTransfer.rt]
theorem sc_c {φ : G K n → ℂ} (s : IsSmoothBoundedCuspidal φ) (c : ℂ) : IsSmoothBoundedCuspidal (c • φ) := by
  obtain ⟨U, hU, hf⟩ := s.lev
  refine ⟨⟨⟨continuous_const.mul s.cont, fun γ g => by simp [s.inv]⟩, fun g b hb ν E q x => ?_⟩, smoothFunction_const_mul s.sm c,
    ⟨U, hU, fun u hu g => by simp [hf u hu]⟩, fun k => (s.bd k).elim fun B h => ⟨_, sem_const_mul s.sm h c⟩⟩
  exact (integral_const_mul c _).trans (mul_eq_zero_of_right c (s.cuspidalTranslate g b hb ν E q x))
theorem sc_a {φ ψ : G K n → ℂ} (s : IsSmoothBoundedCuspidal φ) (t : IsSmoothBoundedCuspidal ψ) : IsSmoothBoundedCuspidal (φ + ψ) := by
  obtain ⟨U, hU, hf⟩ := s.lev
  obtain ⟨V, hV, hg⟩ := t.lev
  have F : Fam (Measure.count : Measure Bool) fun y => if y then φ else ψ := by
    refine ⟨continuous_prod_of_discrete_left.2 fun y => ?_, fun y => ?_, fun y => ?_,
      ⟨U ⊓ V, ?_, fun y => ?_⟩, fun k => ?_⟩
    · cases y; exacts [t.cont, s.cont]
    · cases y; exacts [t.toCu, s.toCu]
    · cases y; exacts [t.sm, s.sm]
    · exact hU.inter hV
    · cases y
      exacts [fun u hu => hg u hu.2, fun u hu => hf u hu.1]
    · obtain ⟨A, hA⟩ := s.bd k
      obtain ⟨B, hB⟩ := t.bd k
      refine ⟨fun y => if y then A else B, Integrable.of_finite, fun y => ?_⟩
      cases y; exacts [hB, hA]
  convert F.sc using 1
  funext g
  rw [integral_fintype Integrable.of_finite]
  simp [Measure.real]
theorem sc_0 : IsSmoothBoundedCuspidal (0 : G K n → ℂ) := by
  have F : Fam (0 : Measure Empty) fun (y : Empty) (_ : G K n) => (0 : ℂ) := by
    refine ⟨continuous_prod_of_discrete_left.2 fun y => y.elim, fun y => y.elim, fun y => y.elim,
      ⟨⊤, isOpen_univ, fun y => y.elim⟩, fun k => ⟨fun _ => 0, by simp, fun y => y.elim⟩⟩
  simpa [Pi.zero_def] using F.sc
theorem fac_add {b : Bool} {π : Cusp K (Fin n)} {w w' : ArchimedeanGL₃ K n → ℂ} (c : ℂ) (h : Fac b π w) (h' : Fac b π w') :
    Fac b π (c • w + w') := fun W hW => by
  obtain ⟨φ, m, s, e⟩ := h W hW
  obtain ⟨φ', m', s', e'⟩ := h' W hW
  refine ⟨c • φ + φ', π.1.add_mem (π.1.smul_mem c m) m', sc_a (sc_c s c) s', ?_⟩
  rw [RankinSelbergTheory.H.partialWhittakerCoefficient_add (L2.ps_χb b) (s.cont.const_smul c) s'.cont, RankinSelbergTheory.H.partialWhittakerCoefficient_smul, e, e']
  funext g
  simp [RankinSelbergTheory.pW, add_mul, mul_assoc]
theorem fac_0 {b : Bool} {π : Cusp K (Fin n)} : Fac b π 0 := fun W hW =>
  ⟨0, π.1.zero_mem, sc_0, by funext g; simp [PartialWhittakerCoefficient, RankinSelbergTheory.pW]⟩
theorem facOpP : FacOp := fun K _ _ _ n π b hu =>
  ⟨fun w w' c h h' => fac_add c h h', fac_0, fun w x h => whittaker_closed_rightTranslate x h, fun w v p hp hc h => whittaker_closed_integral_compact v hp h⟩
end ConvolvedKernels
end CyclicBaseChange.I
end
end
