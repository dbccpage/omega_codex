import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle

namespace ProPGrothendieck.HyperbolicCurves
theorem n0p_of (_hB : CharacterDiscOfFreeGroup ∧ ProperRingLawsAndGerms ∧ ProperSmallGrowthVanishing ∧ AnalyticAlgebraDomainProperties ∧ TT ∧ SL ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂) (n0a : N0a) (n0c : N0c) : N0p := by
  intro p _ X hp Q _ _ _ _ _ _ A P _ _ _ _ A₀ A₁ φ h1 h2 h3 h4 h5 _
  by_cases h : ∃ V, A.IsCuspPlace V
  · exact n0a p X hp Q A P A₀ A₁ φ h1 h2 h3 h4 h5 h
  · exact n0c p X hp Q A P A₀ A₁ φ h1 h2 h3 h4 h5 (not_exists.1 h)
end ProPGrothendieck.HyperbolicCurves
