import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.Main
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.AbelianCharacters
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.CyclicLayerMultiplicity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.CharacterMultiplicity
open LocalCorrespondence (lf)
def CycMultR : Prop := AllL fun _ _ r => AllExt fun F K _ _ _ _ _ => IsGalois F K →
  (Module.finrank F K).Prime → ∀ (S : RamanujanSelberg.RealIsobaricSum F) (S' : RamanujanSelberg.RealIsobaricSum K), IsSum S → IsSum S' → EqAtAlmostAllPlaces (isobaricSumDatum S') (res K (isobaricSumDatum S)) →
  ∀ (φ : Fam F) (θ X : Fam K), OfSum r S φ → Res φ θ → OfSum r S' X → X.n = θ.n ∧
  ∀ (w : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf w)), e.Over →
    ∀ (μ : (lf (w.under (𝓞 F))).W →* ℂˣ) (μ' : (lf w).W →* ℂˣ), IsOpen {g | μ g = 1} → (∀ g' g, e.Im g' g → μ' g' = μ g) →
      mult (X.fin w) μ' = mult (θ.fin w) μ'
def NCycMultR : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → FunGam → FunSum → ParameterEqOfGammaFactorEq → EL.WDa → EL.WDb → EL.WDc →
  AbelianExtensionCharacters.StepChars → AbelianExtensionCharacters.Conj → CycMultR
def NLayerMult : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → Main → Ops → CycMultR → ResMult → LayerMult
def ReductionToCyclicMultiplicity : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → Main → Ops → FunGam → ParameterEqOfGammaFactorEq → FunSum → BrauerD → InducedFamilyCharacter.IndTr → DeligneLocalConstants.Loc → XiUnr →
  LayerMult → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma
end ArtinGalois.CyclicLayerMultiplicity
