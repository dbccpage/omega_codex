import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.Statements
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.ExactCyclicBaseChange
open ArtinGalois.Aut ArtinGalois.Pair
def CycEx : Prop := AllExt fun F K _ _ _ _ _ => IsGalois F K → IsCyclic (K ≃ₐ[F] K) →
  ∀ f : RamanujanSelberg.Form F, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum K, IsExactBaseChange f S
def BaseChangeLemmaOfExactness : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → CycEx → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma
end ArtinGalois.ExactCyclicBaseChange
