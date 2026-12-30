import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianMoments.LocalBound
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.GaussianLocalMoments
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.PW DworkFamily.St ArtinGalois.FieldTowers NumberField
def LocalMeanDerivativesVanish : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw),
  (∀ v, IsProbabilityMeasure ((worldOfWeightMass T Tw n gc D).hμ v)) →
  ∀ (i : (worldOfWeightMass T Tw n gc D).Fam) (v : (base T).V) (b : (base T).P → ℂ) (F : Finset (base T).P),
    (∀ p, b p ≠ 0 → p ∈ F) → ∀ j : ℕ, 1 ≤ j → j ≤ (worldOfWeightMass T Tw n gc D).n →
      iteratedDeriv j (phi (worldOfWeightMass T Tw n gc D) i v b) 0 = 0
def GaussianMomentsOfDerivatives : Prop := LocalMeanDerivativesVanish → LowDegreeMomentsGaussian
end ArtinGalois.GaussianLocalMoments
