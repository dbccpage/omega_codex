import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.LocalFunctionalEquation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoleOrdersAuxiliary
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction

theorem main : RationalFunctionPoleLocation → RationalFunctionZeroHeightBound → RayGivesPole → WhittakerRays.St_o1 := by
  intro ha hb hc k _ _ _ _ v f o he hg z hz
  exact ⟨⟨fun h => ha k v f o he hg z hz h, fun h => hc k v f o z hg h⟩, fun h => hb k v f o he hg z hz h⟩

end GeneralLinearForms.Proofs₂.PoleOrdersAuxiliary
