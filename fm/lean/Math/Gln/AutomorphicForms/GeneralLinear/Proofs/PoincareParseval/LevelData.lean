import Gln.AutomorphicForms.GeneralLinear.PoincareParseval.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParsevalLevelData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

theorem main : NumberFieldPlaces.St_q1 → ConverseTheoremPreliminaries.ExistsLocalLevelsAndUniformisers → PoincareParseval.ExistsDataOffFiniteSet := by
  intro hq hl k _ _ m T hF
  haveI := (hq k).2.1
  obtain ⟨δ, ϖ, h⟩ := hl k
  obtain ⟨u₁, h1, t, ξ, hξ, hf⟩ := hF T
  obtain ⟨u₀, h0⟩ := Infinite.exists_notMem_finset (insert u₁ T)
  obtain ⟨u₂, h2⟩ := Infinite.exists_notMem_finset (insert u₀ (insert u₁ T))
  simp only [Finset.mem_insert, not_or] at h0 h2
  exact ⟨⟨u₀, u₁, u₂, δ u₀, ϖ u₀, t, ξ⟩, ⟨h0.1, Ne.symm h2.1, Ne.symm h2.2.1, (h u₀).1, (h u₀).2, hξ⟩, h0.2, h1, h2.2.2, hf⟩

end GeneralLinearForms.Proofs₂.PoincareParsevalLevelData
