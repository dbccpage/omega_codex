import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.FamilyOperations
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.CyclicTraceCompatibility
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)
def CycTr : Prop := AllL fun _ _ r => ArtinGalois.Pair.AllExt fun F K _ _ _ _ _ => IsGalois F K → (Module.finrank F K).Prime →
  ∀ (S : RamanujanSelberg.RealIsobaricSum F) (S' : RamanujanSelberg.RealIsobaricSum K), IsSum S → IsSum S' → EqAtAlmostAllPlaces (isobaricSumDatum S') (res K (isobaricSumDatum S)) →
  ∀ (w : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf w)), e.Over → w.asIdeal.ramificationIdx (𝓞 F) = 1 →
  ∀ (m : ℕ) (V : LocalCorrespondence.WD (lf (w.under (𝓞 F))) m) (V' : LocalCorrespondence.WD (lf w) m),
    IsobaricHasFiniteParameter r (w.under (𝓞 F)) S V → IsobaricHasFiniteParameter r w S' V' → ∀ g' g, e.Im g' g → V'.tr g' = V.tr g
def BaseChangeLemmaOfTraceCompatibility : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → CycTr → ArtinGalois.E.Ops → ArtinGalois.E.FunGam → ArtinGalois.E.ParameterEqOfGammaFactorEq → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma
def CycTrN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops → ArtinGalois.E.FunGam → ArtinGalois.E.ParameterEqOfGammaFactorEq → CycTr
end ArtinGalois.CyclicTraceCompatibility
