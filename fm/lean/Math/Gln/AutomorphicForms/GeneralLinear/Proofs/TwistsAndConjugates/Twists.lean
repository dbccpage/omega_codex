import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.TwistedSatakeParameters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistsOfForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.TwistsAndConjugates

theorem main : UniformiserAndDetCompatibility → St_tw := by
  intro hp k _ _ f χ hχ
  obtain ⟨m, pos, ψ, hψ⟩ := χ
  dsimp only at hχ
  subst hχ
  exact ⟨⟨f.n, f.pos, tw f.φ ψ, tw_cusp f.cusp hψ⟩, fun v a z ha hz => tw_sat hp v ha hz⟩

end GeneralLinearForms.Proofs₂.TwistsOfForms
