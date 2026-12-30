import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerExponentMainBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound

theorem main : WhittakerRays.TotallyRealWhittakerExponentBound → WhittakerExponentBound.ExponentHeightBoundDegreeOne → WhittakerExponentBound.St_t10 := by
  intro hF hQ h0 k _ _ _ _ v f δ α hb hr
  by_cases h1 : Module.finrank ℚ k = 1
  · exact hQ h0 k v h1 f δ α hb hr
  · have hpos : 0 < Module.finrank ℚ k := Module.finrank_pos
    refine hF k v (fun S hS => (h0 k).2 (fun 𝒯 ht _ => ht k (Or.inl inferInstance)) S hS) (by omega) f δ α hb hr

end GeneralLinearForms.Proofs₂.WhittakerExponentMainBound
