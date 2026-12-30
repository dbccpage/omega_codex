import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.DepthTransfer
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.CuspidalSupports
import Gln.Functoriality.Statements.Statements.LocalLanglands.Conductors
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.LocalClassFieldConductor
def ArtinReciprocityCommutesWithNorm : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (x y : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x y)
  (w' : y.W) (w : x.W), j.Im w' w → ((a x w : x.Kˣ) : x.K) = j.nm ((a y w' : y.Kˣ) : y.K)
def CharCond : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (x : LocalCorrespondence.LF) (χ : LocalCorrespondence.WD x 1)
  (ϖ : x.Kˣ), RamanujanSelberg.Unif x.v ϖ → ∀ m : ℕ,
  (ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε χ ≤ m ↔ ∀ w : x.W, LocalCorrespondence.LF.deg w = 0 → ArtinGalois.EllipticPrimeRank.Congr x ϖ m (a x w : x.K) → χ.ρ w = 1)
def DepthRestrictionOfReciprocity : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → WeilDeligneDictionary.Conductors → LocalCorrespondence.All → ArtinReciprocityCommutesWithNorm → CharCond → ArtinGalois.UniformDepthTransfer.DepthResZ
def CondResLowC : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → WeilDeligneDictionary.Conductors → LocalCorrespondence.All → ArtinReciprocityCommutesWithNorm → CharCond → ArtinGalois.InertialTypeConductor.CondResLow
def CondResUpC : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → WeilDeligneDictionary.Conductors → LocalCorrespondence.All → ArtinReciprocityCommutesWithNorm → CharCond → ArtinGalois.TopFieldSupport.CondResUp
end ArtinGalois.LocalClassFieldConductor
