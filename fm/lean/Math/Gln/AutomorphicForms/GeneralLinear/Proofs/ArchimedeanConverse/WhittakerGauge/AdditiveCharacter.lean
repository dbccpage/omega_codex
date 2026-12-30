import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.WhittakerGauge.FinitePlaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealComponents.Superdiagonal
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.GrowthBounds.RealEvaluation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerGaugeEstimate
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.GodementJacquet.WhittakerCharacterFactorisation (gr_eq gr_uni gr_sup sup_map sup_one psi_ev psi_prod additiveCharacter_eq_prod_exp)
open GeneralLinearForms.GodementJacquet.RealEvaluationScalars (evF realComponent_eq_map_infinitePart map_realEval_scalar_eq_diagonalUnit ev_le)

theorem additiveChar_one_mul (x : ℝ) : ArchimedeanWhittaker.ek ((1 : ℝ) * x) = exp (2 * Real.pi * I * (x : ℂ)) := by
  unfold ArchimedeanWhittaker.ek ArchimedeanWhittaker.dd
  simp

end GeneralLinearForms.Proofs₂.WhittakerGaugeEstimate
