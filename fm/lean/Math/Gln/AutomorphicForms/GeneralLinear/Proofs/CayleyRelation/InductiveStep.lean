import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.ZetaIntegralRecursion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyInductiveStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.DeterminantOperators GeneralLinearForms.CayleyRelation

theorem main : CayleyRelation.CompletionRealOrComplex → CayleyRelation.CayleyOperatorOneStep → CayleyRelation.St_step := by
  intro hexE h1 k _ _ _ n σ M Φ l t b w hΦ hWI hb
  rcases (hexE k σ).2.2 with ⟨⟨e⟩⟩ | ⟨e, he1, he2⟩
  · exact (h1 k n σ).1 e M Φ (l σ) t b w hΦ ((hWI σ).2.1 e) hb
  · exact (h1 k n σ).2 e he1 he2 M Φ (l σ) t b w hΦ ((hWI σ).2.2 e he1 he2) hb

end GeneralLinearForms.Proofs₂.CayleyInductiveStep
