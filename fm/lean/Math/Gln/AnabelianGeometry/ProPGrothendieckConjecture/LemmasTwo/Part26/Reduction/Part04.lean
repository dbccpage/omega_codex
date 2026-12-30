import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.D
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
def DiscRingIsLocalRing : Prop := CurveTowers.F.ForAllDerivationFields fun p _ F _ _ v D L => ∀ (W W' : ResidueDisc₂ F) s (f : Polynomial W.A), ∀ η ∈ W'.A, IsDiscParameter₂ v D L W s → IsDiscParameter₂ v D (IntermediateField.adjoin (Qb p) (insert η L)) W' s → W'.W = W.W → W.A ≤ W'.A →
  f.Monic → f.aeval η = 0 → W.valuation (f.derivative.aeval η) = 1 → Lo W W'
def DiscRingImplications : Prop := Z.TowerLayersStatement → DiscRingIsLocalRing → DiscLiftsToPointField
end ProPGrothendieck.MotivicMarkedExtensions.T1.D
