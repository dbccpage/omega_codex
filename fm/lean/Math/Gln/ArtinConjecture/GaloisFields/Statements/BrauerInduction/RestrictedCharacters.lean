import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.CharacterMultiplicities
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.CharacterMultiplicity
def ResChars : Prop := ∀ (x y : LocalCorrespondence.LF) (e : LocalCorrespondence.Ext x y) (m : ℕ) (χ : Fin m → LocalCorrespondence.WD x 1) (V : LocalCorrespondence.WD x m) (U : LocalCorrespondence.WD y m),
  LocalCorrespondence.WD.IsSum χ 0 V → LocalCorrespondence.WD.IsRes e V U → ∃ χ' : Fin m → LocalCorrespondence.WD y 1, LocalCorrespondence.WD.IsSum χ' 0 U
def ParameterLemmaOfMultiplicities : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops → BrauerCoreM → LayerMult → ArtinGalois.AutomorphicHeckeAnalysis.LocFinF →
  ArtinGalois.BrauerLocalParameter.ImSurj → ArtinGalois.BrauerParameterFamilies.SumParameterFiniteComponent → ResMult → ResChars → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma
end ArtinGalois.CharacterMultiplicity
