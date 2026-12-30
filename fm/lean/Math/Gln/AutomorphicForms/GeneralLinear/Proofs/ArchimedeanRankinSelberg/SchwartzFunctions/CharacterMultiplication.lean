import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.SliceLemma

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.CharacterMultiplication
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem iteratedDeriv_exp_mul_I₂ (n : ℕ) : iteratedDeriv n (fun t : ℝ => Complex.exp ((t : ℂ) * I)) = fun t : ℝ => I ^ n * Complex.exp ((t : ℂ) * I) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * I)) (Complex.exp ((t : ℂ) * I) * (1 * I)) t :=
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).cexp
    have h2 := h1.const_mul (I ^ n)
    rw [h2.deriv]; ring

theorem tg : Function.HasTemperateGrowth fun t : ℝ => Complex.exp ((t : ℂ) * I) := by
  refine ⟨?_, fun n => ⟨0, 1, fun t => ?_⟩⟩
  · exact ((Complex.ofRealCLM.contDiff).mul contDiff_const).cexp
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_mul_I₂]
    simp [Complex.norm_exp_ofReal_mul_I]

theorem main : SchwartzMulCharacter := by
  intro E _ _ _ X lam
  have h : Function.HasTemperateGrowth fun e : E => Complex.exp ((lam e : ℂ) * I) := tg.comp lam.hasTemperateGrowth
  refine ⟨SchwartzMap.smulLeftCLM ℂ (fun e : E => Complex.exp ((lam e : ℂ) * I)) X, fun e => ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply h, smul_eq_mul, mul_comm]

end GeneralLinearForms.Proofs₂.CharacterMultiplication
