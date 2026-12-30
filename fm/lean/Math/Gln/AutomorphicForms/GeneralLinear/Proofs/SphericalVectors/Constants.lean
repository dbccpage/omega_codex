import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.CommonVector
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlaceNorms.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalVectorConstants
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SphericalVectors

theorem main : SatakeUniqueness.SatakeParametersUnique₂ → St_cst := by
  intro hU k _ _ f g hs
  haveI : Infinite (Pl k) := (GeneralLinearForms.Proofs₂.PlaceNormsFirst.main k).2.1
  have h : g.n = f.n := by
    obtain ⟨v, r, h1, h2⟩ := hs.exists
    exact h2.1.symm.trans h1.1
  obtain ⟨n, pos, φ, c⟩ := g
  obtain ⟨m, pos', φ', c'⟩ := f
  dsimp only at h
  subst h
  refine ⟨rfl, ?_⟩
  rintro p ⟨hc, hS, hM⟩
  refine ⟨hc, ?_, hM⟩
  filter_upwards [hs, hS] with v ⟨r, h1, h2⟩ ⟨a, h3, h4⟩
  have := hU k ⟨n, pos, φ, c⟩ v r a h2 h3
  subst this
  exact ⟨r, h1, h4⟩

end GeneralLinearForms.Proofs₂.SphericalVectorConstants
