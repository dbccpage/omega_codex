import Gln.AutomorphicForms.GeneralLinear.Group01.Part01
import Gln.AutomorphicForms.GeneralLinear.Background.AdditiveArchimedeanExponents
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BumpFunctions.InvariantConvolution

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ScalarMatrixDeterminant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem det_dia_eq_pow₂ {k : Type} [Field k] [NumberField k] {n : ℕ} (t : (Ad k)ˣ) :
    GeneralLinearGroup.det (blockScalarDiagonal n t : G k n) = t ^ n := by
  apply Units.ext
  simp [blockScalarDiagonal, Matrix.det_diagonal, Fin.is_lt]

theorem ln_pow_eq_mul {k : Type} [Field k] [NumberField k] (hL : IdeleLogNormProperties k) (a : (Ad k)ˣ) (m : ℕ) :
    ln (a ^ m) = m * ln a := by
  induction m with
  | zero =>
    have h := hL.mul 1 1
    rw [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ m ih => rw [pow_succ, hL.mul, ih]; push_cast; ring

theorem lnd_dia_eq_mul_ln {k : Type} [Field k] [NumberField k] {n : ℕ} (hL : IdeleLogNormProperties k) (t : (Ad k)ˣ) :
    lnd (blockScalarDiagonal n t : G k n) = n * ln t := by
  rw [lnd, det_dia_eq_pow₂, ln_pow_eq_mul hL]
