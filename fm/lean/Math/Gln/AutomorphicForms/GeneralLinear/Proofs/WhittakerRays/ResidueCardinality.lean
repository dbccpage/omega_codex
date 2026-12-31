import Gln.AutomorphicForms.GeneralLinear.WhittakerRays.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerRaysResidueCardinality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

theorem one_lt_q {k : Type} [Field k] [NumberField k] (v : Pl k) : 1 < q v := by
  unfold q; exact_mod_cast HeightOneSpectrum.one_lt_absNorm v

end GeneralLinearForms.Proofs₂.WhittakerRaysResidueCardinality
