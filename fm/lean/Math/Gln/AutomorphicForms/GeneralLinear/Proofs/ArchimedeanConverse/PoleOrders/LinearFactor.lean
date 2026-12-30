import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.PoleOrders.ProductOrder

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.VanishingOrderOfProducts
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

theorem lin_ne (u : ℝ) (s : ℂ) (h : s.re ≠ 1) : s - 1 - u * I ≠ 0 := by
  intro h0
  have := congrArg Complex.re h0
  simp at this
  exact h (by linarith)

end GeneralLinearForms.Proofs₂.VanishingOrderOfProducts
