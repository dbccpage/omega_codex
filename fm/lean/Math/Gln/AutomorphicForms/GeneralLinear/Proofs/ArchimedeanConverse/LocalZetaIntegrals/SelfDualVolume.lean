import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.RealQuadraticExtension
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticInduction.GlobalFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelfDualVolume
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.QuadraticInductionParameterSum (glob comb nz ShiftedParameterMultiset ER_RR_eq_prod EL_RR_eq_prod)
open GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter (norm_dirichletPlaceValue_le_one)

theorem sd_vol : IsSelfDualMeasure (volume : Measure ℝ) := by
  refine ⟨inferInstance, ?_⟩
  have : dd ℝ = 1 := by simp [dd]
  simp only [this, Nat.cast_one, mul_one, Real.norm_eq_abs, sq_abs]
  have h := integral_gaussian Real.pi
  rw [div_self Real.pi_ne_zero, Real.sqrt_one] at h
  exact h

end GeneralLinearForms.Proofs₂.SelfDualVolume
