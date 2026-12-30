import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.Entireness
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.EntirenessBoundedConductor
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.EntirenessBoundedConductor
def TwCond : Prop := ArtinGalois.Par.AllL fun _ ε r => ArtinGalois.Par.AllF fun F _ _ =>
  ∀ (f g : RamanujanSelberg.Form F), ArtinGalois.Aut.Sph f.φ → ArtinGalois.Aut.Sph g.φ → ∀ y : ℝ, ArtinGalois.AutomorphicAnalyticInputs.Tw f g y →
  ∀ (u : RamanujanSelberg.Pl F) (U : LocalCorrespondence.WD (LocalCorrespondence.lf u) f.n) (U' : LocalCorrespondence.WD (LocalCorrespondence.lf u) g.n),
  ArtinGalois.Aut.HasFiniteLocalParameter r u f.φ U → ArtinGalois.Aut.HasFiniteLocalParameter r u g.φ U' → ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U'

def EntRankW : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality →
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma →
  ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k), BaseField' k → T.d < Tw.N →
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ c : ℕ,
  ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t → ∀ SK : RamanujanSelberg.RealIsobaricSum K, (∀ i, ArtinGalois.Aut.Sph (SK.f i).φ) →
    IsBC (hS.le1.trans hS.le2) t SK →
    letI := ArtinGalois.alg (hS.le1.trans hS.le2)
    ∀ (j : Fin SK.r) (g : RamanujanSelberg.Form K), ArtinGalois.Aut.Sph g.φ → g.n = T.B.n →
    (∀ u : RamanujanSelberg.Pl K, u.under (𝓞 k) ∈ Tw.Sd → ∀ U : LocalCorrespondence.WD (LocalCorrespondence.lf u) g.n, ArtinGalois.Aut.HasFiniteLocalParameter r u g.φ U →
      ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U ≤ c) →
    ∀ y : ℝ, ¬ ArtinGalois.AutomorphicAnalyticInputs.Tw (SK.f j) g y

def EntireRankOfTwistConductor : Prop := ArtinGalois.RamifiedPlaceBounds.MemCondW → TwCond → EntRankW
def TwCondN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.BaseChangeIntermediate.NearPar → TwCond
end ArtinGalois.EntirenessBoundedConductor
