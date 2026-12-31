import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeSeries.TermContinuity
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AutomorphicGluing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.SecondHeckeSeriesProperties
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.SecondHeckeSeriesConvergence

theorem main : AdelicBasicFactsHold → AdelicAnalysis.St_cmp → St_hpR → St_Bsm := by
  intro kit _ hR k _ _ _ _ m X hB hD g hg
  obtain ⟨C0, hP⟩ := hpOf hR X hB
  obtain ⟨hh, g₀, hO, -, eg⟩ := dec kit X.S g hg
  obtain ⟨C, r, -, hU⟩ := unif kit X hB hD C0 hP g₀ hO 0 (lnd hh)
  refine Summable.of_norm_bounded (g := fun j : ℕ => (1 / 2 : ℝ) ^ j * (C * nm (glInfiniteComponent g) ^ r * Real.exp ((0 : ℕ) * lnd hh)))
    (summable_geometric_two.mul_right _) fun j => ?_
  have := hU j (glInfiniteComponent g) hh le_rfl
  rw [← eg] at this
  exact this

end GeneralLinearForms.Proofs₂.SecondHeckeSeriesProperties
