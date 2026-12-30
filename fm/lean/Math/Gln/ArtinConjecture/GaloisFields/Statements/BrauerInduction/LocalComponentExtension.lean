import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.CharacterMultiplicities
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.CharacterMultiplicity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)
def XiExt : Prop := AllL fun _ _ r => ∀ (F M L : DworkFamily.St.Fld) [NumberField F] [NumberField M] [NumberField L]
  (hM : F ≤ M) (hL : M ≤ L), FiniteDimensional ℚ L → (letI := ArtinGalois.alg (hM.trans hL); IsGalois F L) →
  ∀ ξ : RamanujanSelberg.Form M, ArtinGalois.InducedDatumApproximation.FinChar ξ → (letI := ArtinGalois.alg hL; EqAtAlmostAllPlaces (res L (cuspFormDatum ξ)) 1) → ∀ c : Fam M, OfForm r ξ c →
  ∀ u : RamanujanSelberg.Pl F, ArtinGalois.BrauerParameterFamilies.UnrIn F L (hM.trans hL) u → letI := ArtinGalois.alg hM;
  ∀ (w : RamanujanSelberg.Pl M) (e : LocalCorrespondence.Ext (lf u) (lf w)), w.asIdeal.under (𝓞 F) = u.asIdeal → e.Over →
    ∃ χ : (lf u).W →* ℂˣ, IsOpen {g | χ g = 1} ∧ ∀ g' g, e.Im g' g → (c.fin w).tr g' = (χ g : ℂ)
def BrauerCoreMultiplicityOfInputs : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops → ArtinGalois.E.FunGam → ArtinGalois.E.ParameterEqOfGammaFactorEq → ArtinGalois.BaseChangeIntermediate.FunSum →
  ArtinGalois.BaseChangeIntermediate.BrauerD → ArtinGalois.InducedFamilyCharacter.IndTr → ArtinGalois.DeligneLocalConstants.Loc → XiExt → BrauerCoreM
end ArtinGalois.CharacterMultiplicity
