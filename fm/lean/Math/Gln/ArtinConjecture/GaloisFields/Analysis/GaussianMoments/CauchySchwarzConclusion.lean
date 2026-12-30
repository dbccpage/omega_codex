import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianMoments.Defs
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.GaussianLocalMoments
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.PW DworkFamily.St ArtinGalois.FieldTowers NumberField
def TowerCauchySchwarzBound : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (c : Consts), ∃ N₀ : ℕ, ∀ (Tw : Tower2 k) (n : ℕ)
  (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw), BaseField k → Tw.N = 2 * n + 1 → N₀ ≤ Tw.N →
  (∀ v, IsProbabilityMeasure ((worldOfWeightMass T Tw n gc D).hμ v)) → LocalMeanExpansion (worldOfWeightMass T Tw n gc D) → GaussianMomentBallBound (worldOfWeightMass T Tw n gc D) c
def MomentLemmaOfTowerBound : Prop := LocalHaarProbabilities → LowDegreeMomentsGaussian → TowerCauchySchwarzBound → ArtinGalois.PW.SecondCompactGroupLemmaClause
end ArtinGalois.GaussianLocalMoments
