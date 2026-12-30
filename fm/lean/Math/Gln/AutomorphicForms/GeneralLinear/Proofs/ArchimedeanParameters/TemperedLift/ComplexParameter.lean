import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TemperedLift.Existence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedLiftComplexParameter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.ParameterBaseChange (ev_of)

theorem rAB (m : ℕ) : (([((m : ℤ), (0 : ℂ))] : List CharacterEntry) : Multiset CharacterEntry).map (rA ℂ) + (([((m : ℤ), (0 : ℂ))] : List CharacterEntry) : Multiset CharacterEntry).map (rB ℂ) =
    {(m : ℂ) / 2, -(m : ℂ) / 2} := by
  have hd : dd ℂ = 2 := Complex.finrank_real_complex
  rw [Multiset.coe_singleton, Multiset.map_singleton, Multiset.map_singleton, Multiset.singleton_add, Multiset.insert_eq_cons]
  simp only [rA, rB, hd]
  congr 1
  · push_cast; ring
  · congr 1; push_cast; ring

end GeneralLinearForms.Proofs₂.TemperedLiftComplexParameter
