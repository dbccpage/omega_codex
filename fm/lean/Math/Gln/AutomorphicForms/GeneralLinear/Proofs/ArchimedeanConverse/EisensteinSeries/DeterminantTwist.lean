import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.EisensteinSeries.Sections
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.Continuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.Level
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.ContinuityFromLevel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinVerticalLines
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.RealGroupAdmissibility (sd_vol)
open GeneralLinearForms.Proofs₂.EisensteinSections (gaugeCondition_congr logNormDet_jA)
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (ch0)
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk (logNormDet_mul₄)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem logNormDet_one (hl : AdelicAnalysis.AllIdeleLogNormProperties) : lnd (1 : G k n) = 0 := by
  have := logNormDet_mul₄ hl (1 : G k n) 1
  rw [mul_one] at this; linarith

def dE (hl : AdelicAnalysis.AllIdeleLogNormProperties) : G k n →* ℝˣ where
  toFun g := Units.mk0 (Real.exp (lnd g)) (Real.exp_ne_zero _)
  map_one' := by ext; simp [logNormDet_one hl]
  map_mul' g h := by ext; simp [logNormDet_mul₄ hl, Real.exp_add]

def dA : ℝˣ →* ℝˣ := Units.map (absHom : ℝ →*₀ ℝ).toMonoidHom

def determinantTwistCharacter (hl : AdelicAnalysis.AllIdeleLogNormProperties) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) : G k n →* ℝˣ :=
  (GeneralLinearGroup.det.comp (gA A τ)) * dE hl * (dA.comp (GeneralLinearGroup.det.comp (gA A τ)))⁻¹

theorem mdR (x : ℝ) : md x = |x| := by
  unfold md dd; simp

theorem gg_exp_lnd_mul (hc : St_cmp) (hl : AdelicAnalysis.AllIdeleLogNormProperties) (hP : WeakEquationPermTranslateInvariance) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (L : List CharacterEntry) (w : G k n → ℂ)
    (hw : GG volume (jA A τ) L w) (z : ℂ) : GG volume (jA A τ) (shiftExponents L (-z)) fun g => exp (-z * lnd g) * w g := by
  have h1 := (hP ℝ volume sd_vol n _ (jA A τ) L w hw).2.2.2 (determinantTwistCharacter hl A τ) ((0 : ℤ), -z) fun y => by
    ext
    have y0 : y.val.det ≠ 0 := (GeneralLinearGroup.det y).ne_zero
    have : (determinantTwistCharacter hl A τ (jA A τ y)).val = y.val.det * Real.exp (lnd (jA A τ y : G k n)) * |y.val.det|⁻¹ := by
      simp [determinantTwistCharacter, dE, dA, GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.archProjection_archEmbedding, absHom]
    rw [this, logNormDet_jA (hc k n), mdR, Real.exp_log (abs_pos.2 y0), mul_assoc, mul_inv_cancel₀ (abs_ne_zero.2 y0), mul_one]
    rfl
  have e : L.map (· + ((0 : ℤ), -z)) = shiftExponents L (-z) := by
    unfold shiftExponents; congr 1; funext x; exact Prod.ext (by simp) (by simp)
  rw [e] at h1
  refine gaugeCondition_congr volume _ _ h1 fun g => ?_
  rw [ch0, mul_comm]
  congr 1
  have d0 : (GeneralLinearGroup.det (gA A τ g)).val ≠ 0 := (GeneralLinearGroup.det (gA A τ g)).ne_zero
  have : (determinantTwistCharacter hl A τ g).val = (GeneralLinearGroup.det (gA A τ g)).val * Real.exp (lnd g) * |(GeneralLinearGroup.det (gA A τ g)).val|⁻¹ := by
    simp [determinantTwistCharacter, dE, dA, absHom]
  unfold mp
  rw [this, mdR, abs_mul, abs_mul, abs_inv, abs_abs, mul_right_comm, mul_inv_cancel₀ (abs_ne_zero.2 d0), one_mul, abs_of_pos (Real.exp_pos _), Real.log_exp]

end GeneralLinearForms.Proofs₂.EisensteinVerticalLines
