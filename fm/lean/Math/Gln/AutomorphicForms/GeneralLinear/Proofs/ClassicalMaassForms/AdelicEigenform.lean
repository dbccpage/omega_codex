import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.MaassParameter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicEigenform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

theorem main : St_Cl → MaassFormGivesAdelicEigenform := by
  intro hCl n N l φ hM
  obtain ⟨hs, f, S, a, hn, hS, hP, hτ⟩ := hCl n N l φ hM
  refine ⟨hs, hM.2.2.2.1, f, S, a, hn, ⟨N, hM.2.1, Or.inl inferInstance, hS⟩, hP, ?_, hτ⟩
  exact Filter.eventually_cofinite.2 (S.finite_toSet.subset fun v hv => by
    by_contra hn
    exact hv ⟨a v, hP v hn⟩)

end GeneralLinearForms.Proofs₂.AdelicEigenform
