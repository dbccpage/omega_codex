import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.TraceCompatibility
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.CyclicTraceRestriction
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)
def CycTrA : Prop := AllL fun _ _ r => ArtinGalois.Pair.AllExt fun F K _ _ _ _ _ => IsGalois F K → (Module.finrank F K).Prime →
  ∀ (S : RamanujanSelberg.RealIsobaricSum F) (S' : RamanujanSelberg.RealIsobaricSum K), IsSum S → IsSum S' → EqAtAlmostAllPlaces (isobaricSumDatum S') (res K (isobaricSumDatum S)) →
  ∀ (w : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf w)), e.Over → w.asIdeal.ramificationIdx (𝓞 F) = 1 →
  ∀ (m : ℕ) (V : LocalCorrespondence.WD (lf (w.under (𝓞 F))) m) (V' : LocalCorrespondence.WD (lf w) m),
    IsobaricHasFiniteParameter r (w.under (𝓞 F)) S V → IsobaricHasFiniteParameter r w S' V' → (∃ χ : Fin m → LocalCorrespondence.WD (lf (w.under (𝓞 F))) 1, LocalCorrespondence.WD.IsSum χ 0 V) →
    ∀ g' g, e.Im g' g → V'.tr g' = V.tr g
def FunRes : Prop := AllL fun _ ε r => ArtinGalois.Pair.AllExt fun F K _ _ _ _ _ => IsGalois F K → (Module.finrank F K).Prime →
  ∀ (S : RamanujanSelberg.RealIsobaricSum F) (φ : Fam F) (θ : Fam K), IsSum S → OfSum r S φ → Res φ θ → Functional ε r θ
def CyclicTraceOfRestriction : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops → ArtinGalois.E.FunGam → ArtinGalois.E.ParameterEqOfGammaFactorEq → FunRes → CycTrA
end ArtinGalois.CyclicTraceRestriction
