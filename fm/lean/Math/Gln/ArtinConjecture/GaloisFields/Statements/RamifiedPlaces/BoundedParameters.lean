import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.StepLemmas
import Gln.ArtinConjecture.GaloisFields.Families.TowerBaseChange.ToralSupport
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.StepBoundSupport
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

def BdSupp : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (φ : RamanujanSelberg.G k n → ℂ) (π : AutomorphicRepresentationsGL.Cusp k (Fin n)), 0 < n → π.Unitary →
  RamanujanSelberg.Link φ π → ∀ (v : RamanujanSelberg.Pl k) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r v φ V → (ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage V ↔ ∀ c ∈ LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v), LocalHarmonicAnalysis.GeometricLemma.nx c = 0)

def StepBdS : Prop := BaseChangeAndInduction.Cyc fun k k' _ _ _ _ _ _ C => IsTotallyComplex k → ∀ (w : AutomorphicTensorProduct.Pl k') (A : AutomorphicTensorProduct.Isob k)
  (A' : AutomorphicTensorProduct.Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → AutomorphicTensorProduct.WBC C.le A A' →
  ((∀ c ∈ AutomorphicTensorProduct.isobaricSupport A (AutomorphicTensorProduct.und C.le w), LocalHarmonicAnalysis.GeometricLemma.nx c = 0) ↔ ∀ c ∈ AutomorphicTensorProduct.isobaricSupport A' w, LocalHarmonicAnalysis.GeometricLemma.nx c = 0)

def StepBdF : Prop := AllL fun _ _ r => ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K),
  letI := ArtinGalois.alg h
  IsTotallyComplex F → IsGalois F K → (Module.finrank F K).Prime →
  ∀ (A : RamanujanSelberg.RealIsobaricSum F) (A' : RamanujanSelberg.RealIsobaricSum K) (φ : Fam F) (X : Fam K), IsSum A → IsSum A' →
  EqAtAlmostAllPlaces (isobaricSumDatum A') (res K (isobaricSumDatum A)) → OfSum r A φ → OfSum r A' X →
  ∀ w : RamanujanSelberg.Pl K, (ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage (φ.fin (w.under (𝓞 F))) ↔ ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage (X.fin w))

def StepBdJ : Prop := BdSupp → StepBdS → ArtinGalois.AutomorphicAnalyticInputs.LocalComponentsExistUnique₂ → StepBdF
def LocalBoundOfFamilyStepBound : Prop := ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.BoundedStepLemmas.BoundedImageNoMonodromy → StepBdF → ArtinGalois.BoundedStepLemmas.StepEx → ArtinGalois.BoundedStepLemmas.TopSupp → ArtinGalois.RamifiedPlaceBounds.LocBdW
end ArtinGalois.StepBoundSupport
