import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.EulerProduct
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGalois.EntirenessBoundedConductor
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.Par
def EntRankLoc : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality →
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma →
  ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k), BaseField' k → T.d < Tw.N →
  ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t → ∀ SK : RamanujanSelberg.RealIsobaricSum K, IsBC (hS.le1.trans hS.le2) t SK →
    ∀ j : Fin SK.r, T.B.n < (SK.f j).n

def EntRankRed : Prop := EntRankLoc → EntRank
end ArtinGalois.EntirenessBoundedConductor
