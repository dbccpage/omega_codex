import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.EllipticLocal
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.DistinctConstituents
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.EntirenessBoundedConductor
def BCDeep : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality →
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma →
  ∀ (k k' L K : DworkFamily.St.Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : ArtinGalois.FieldTowers.Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : ArtinGalois.FieldTowers.Tower2 k), ArtinGalois.FieldTowers.BaseField' k →
  T.d < Tw.N →
  ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, ArtinGalois.InducedOftenGood.IsMemberWithWeakBaseChange hS Tw e t →
    ∃ SK : RamanujanSelberg.RealIsobaricSum K, (∀ i, ArtinGalois.Aut.Sph (SK.f i).φ) ∧ ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK ∧
      ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ f : RamanujanSelberg.Form k, Tw.Member e t f →
      ∀ w ∈ Tw.Sd, ∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n, ArtinGalois.Aut.Loc w f.φ σ →
      letI := ArtinGalois.alg (hS.le1.trans hS.le2)
      ∃ (u : RamanujanSelberg.Pl K) (j : LocalCorrespondence.Ext (LocalCorrespondence.lf w) (LocalCorrespondence.lf u)) (V : LocalCorrespondence.WD (LocalCorrespondence.lf u) f.n),
        u.under (𝓞 k) = w ∧ j.Over ∧ j.deg ≤ Module.finrank k K ∧ LocalCorrespondence.WD.IsRes j (r _ f.n σ) V ∧
        ArtinGalois.Aut.IsobaricHasFiniteParameter r u SK V

def LocRank : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (x y : LocalCorrespondence.LF) (n e : ℕ) (σ : LocalCorrespondence.Irr x n) (j : LocalCorrespondence.Ext x y) (V : LocalCorrespondence.WD y n), n.Prime → Odd n → ArtinGalois.EllipticPrimeRank.Ell e σ →
  LocalCorrespondence.WD.IsRes j (r x n σ) V → ∀ {ι : Type} [Fintype ι] (d : ι → ℕ) (U : ∀ i, LocalCorrespondence.WD y (d i)) (s : ι → ℂ),
  LocalCorrespondence.WD.IsSum U s V → ∀ i, 0 < d i → n ≤ j.deg * d i

def EntRankArithD : Prop := BCDeep → LocRank → EllLoc → EntRankArith
end ArtinGalois.EntirenessBoundedConductor
namespace ArtinGalois.FamilyConductorBounds
def EntMatchL3 : Prop := ArtinGalois.InducedOftenGood.BCExact → ArtinGalois.BaseChangeIntermediate.NearPar → EntMatchL2
end ArtinGalois.FamilyConductorBounds
