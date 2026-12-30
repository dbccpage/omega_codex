import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.Level

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.EigenvectorLevelLemmas
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

theorem main : AdelicBasicFactsHold → LocalTranslateSumLevel := by
  intro kit k _ _ n S v M μ hv hM hμ
  obtain ⟨M₃, h1, h2, h3⟩ := EigenvectorLevel.main kit k n S M μ hM fun y hy =>
    ⟨(hμ y hy).1, fun w hw => (hμ y hy).2 w fun e => hw (by
      have : w = v := by simpa using e
      exact_mod_cast this ▸ hv)⟩
  exact ⟨M₃, h1, h2 v hv, h3⟩

end GeneralLinearForms.Proofs₂.EigenvectorLevelLemmas
