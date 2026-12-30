import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Sorting.IteratedDbarDerivative

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedFunctionDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals
open GeneralLinearForms.Proofs₂.BolIdentity

def complexBumpOneTwo : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
def th (w : ℂ) : ℂ := (complexBumpOneTwo w : ℝ)

theorem th_so : SO Set.univ th := fun w _ => (Complex.ofRealCLM.contDiff.comp complexBumpOneTwo.contDiff).contDiffAt
theorem th_cs : HasCompactSupport th := complexBumpOneTwo.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
theorem th_one {w : ℂ} (h : ‖w‖ ≤ 1) : th w = 1 := by
  unfold th; rw [complexBumpOneTwo.one_of_mem_closedBall (by simpa [complexBumpOneTwo] using h)]; simp
theorem th_zero {w : ℂ} (h : 2 ≤ ‖w‖) : th w = 0 := by
  unfold th; rw [complexBumpOneTwo.zero_of_le_dist (by simpa [complexBumpOneTwo] using h)]; simp
theorem th_le (w : ℂ) : ‖th w‖ ≤ 1 := by
  unfold th; rw [Complex.norm_real, Real.norm_of_nonneg complexBumpOneTwo.nonneg]; exact complexBumpOneTwo.le_one

theorem ps_in (k : ℕ) (hk : 0 < k) {z : ℂ} (h : ‖z‖ < 1) : db^[k] th z = 0 := by
  have := iterate_db_eqOn_congr (Ω := Metric.ball 0 1) (G := th) (H := fun _ => 1) Metric.isOpen_ball
    (fun w hw => th_one (le_of_lt (by simpa using hw))) k (by simpa using h : z ∈ Metric.ball (0 : ℂ) 1)
  rw [this, iterate_dbar_const 1 k hk]
theorem ps_out (k : ℕ) {z : ℂ} (h : 2 < ‖z‖) : db^[k] th z = 0 := by
  have := iterate_db_eqOn_congr (Ω := {w : ℂ | 2 < ‖w‖}) (G := th) (H := fun _ => 0) (isOpen_lt continuous_const continuous_norm)
    (fun w hw => th_zero (le_of_lt hw)) k h
  rw [this, iterate_dbar_zero]

theorem rpow_le_max_one_two_rpow (a : ℝ) {r : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) : r ^ a ≤ max 1 (2 ^ a) := by
  rcases le_or_gt 0 a with h | h
  · exact le_trans (Real.rpow_le_rpow (by linarith) h2 h) (le_max_right _ _)
  · exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos h1 h.le) (le_max_left _ _)

variable (μ : Measure ℂ) [μ.IsAddHaarMeasure]

theorem bound (h : ℂ → ℂ) (hh : SO Set.univ h) (k : ℕ) (hk : 0 < k) (C a : ℝ) (hb : ∀ y, 1 ≤ ‖y‖ → ‖h y‖ ≤ C * ‖y‖ ^ a) :
    ∃ K : ℝ, ∀ R : ℝ, 1 ≤ R → ‖∫ w, db^[k] h w * th (((R⁻¹ : ℝ) : ℂ) * w) ∂μ‖ ≤ K * ((R⁻¹) ^ k * R ^ 2 * R ^ a) := by
  have hC : 0 ≤ C := by have := hb 1 (by simp); simp at this; exact le_trans (norm_nonneg _) this
  have iψ : Integrable (fun z => ‖db^[k] th z‖) μ :=
    ((so_cont (th_so.it k)).integrable_of_hasCompactSupport (hasCompactSupport_iterate_db th_cs k)).norm
  refine ⟨C * max 1 (2 ^ a) * ∫ z, ‖db^[k] th z‖ ∂μ, fun R hR => ?_⟩
  have R0 : 0 < R := by linarith
  have lne : ((R⁻¹ : ℝ) : ℂ) ≠ 0 := by simpa using R0.ne'
  have so1 : SO Set.univ (fun w => th (((R⁻¹ : ℝ) : ℂ) * w)) :=
    so_comp th_so (fun w _ => (contDiff_const.mul contDiff_id).contDiffAt)
  have cs1 : HasCompactSupport (fun w => th (((R⁻¹ : ℝ) : ℂ) * w)) := th_cs.comp_homeomorph (Homeomorph.mulLeft₀ _ lne)
  rw [integration_by_parts_iterate_dbar μ so1 cs1 k h hh]
  have e1 : (fun w => h w * db^[k] (fun w => th (((R⁻¹ : ℝ) : ℂ) * w)) w) =
      fun w => conj ((R⁻¹ : ℝ) : ℂ) ^ k * (h w * db^[k] th (((R⁻¹ : ℝ) : ℂ) * w)) := by
    funext w; rw [iterate_db_comp_mul th_so]; ring
  rw [e1, integral_const_mul]
  have cv := Measure.integral_comp_smul μ (fun w => h w * db^[k] th (((R⁻¹ : ℝ) : ℂ) * w)) R
  have e2 : (fun x : ℂ => h (R • x) * db^[k] th (((R⁻¹ : ℝ) : ℂ) * (R • x))) = fun x => h (R • x) * db^[k] th x := by
    funext x
    have : ((R⁻¹ : ℝ) : ℂ) * (R • x) = x := by
      rw [Complex.real_smul, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ R0.ne']; simp
    rw [this]
  rw [e2, Complex.finrank_real_complex, abs_of_pos (by positivity), Complex.real_smul] at cv
  have cv' : ∫ w, h w * db^[k] th (((R⁻¹ : ℝ) : ℂ) * w) ∂μ = ((R ^ 2 : ℝ) : ℂ) * ∫ x, h (R • x) * db^[k] th x ∂μ := by
    rw [cv, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ (by positivity)]; simp
  rw [cv']
  have est : ‖∫ x, h (R • x) * db^[k] th x ∂μ‖ ≤ ∫ x, C * (R ^ a * max 1 (2 ^ a)) * ‖db^[k] th x‖ ∂μ := by
    refine norm_integral_le_of_norm_le (iψ.const_mul _) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    rcases lt_or_ge ‖x‖ 1 with h1 | h1
    · rw [ps_in k hk h1]; simp
    rcases lt_or_ge 2 ‖x‖ with h2 | h2
    · rw [ps_out k h2]; simp
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have nR : ‖R • x‖ = R * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg R0.le]
    refine le_trans (hb _ (by rw [nR]; nlinarith)) ?_
    rw [nR, Real.mul_rpow R0.le (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (rpow_le_max_one_two_rpow a h1 h2) (Real.rpow_nonneg R0.le _)) hC
  rw [integral_const_mul] at est
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul, RCLike.norm_conj, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (R⁻¹) ^ k * (R ^ 2 * (C * (R ^ a * max 1 (2 ^ a)) * ∫ x, ‖db^[k] th x‖ ∂μ)) := by gcongr
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.InducedFunctionDecay
