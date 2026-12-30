import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AutomorphicGluing
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.EigenvectorGluingTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

theorem main : AdelicBasicFactsHold → St_Bcv → St_glue → EigenvectorFromZeros.St_ext → AutomorphicGluingAgreement → AutomorphicGluingExists := by
  intro _ bcv glue ext onYP k _ _ _ _ m X a hB hD h5 hS
  have hc := (bcv k m X hB hD).1
  obtain ⟨Φ', hmg, hinv, hlev, hsat, hO⟩ := ext k m X a hB hD (glue k m X hB hc h5) hS
  exact ⟨Φ', hmg, hinv, hlev, hsat, onYP k m X Φ' hB h5 hinv hlev hO⟩

end GeneralLinearForms.Proofs₂.EigenvectorGluingTheorem
