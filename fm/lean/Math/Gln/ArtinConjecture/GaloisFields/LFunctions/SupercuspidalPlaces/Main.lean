import Gln.ArtinConjecture.GaloisFields.LFunctions.SupercuspidalPlaces.FromConstantEpsilon
import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.RamifiedPlacesGeneric
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.GammaEpsilonAtRamifiedPlaces

theorem supercuspidalLocalValue_of_epsilon_constant (hPG : ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData.ParGen) (hE : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductConstancy.EpsConstS) : ArtinGalois.AutomorphicHeckeAnalysis.SupercuspidalFamilyLocalValue.StandardSystemSupercuspidalMean := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SupercuspidalFamilyLocalValue.StandardSystemSupercuspidalMean ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductConstancy.EpsConstS ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ArtinGalois.AsaiFamilyMasses.ForallTwistData at *
  intro k _ _ k' L K _ _ hS T gc hB g R
  obtain ⟨n₀, hn₀⟩ := hE k k' L K hS T gc hB g R
  refine ⟨max n₀ R, fun n hn O => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hn₀ n (le_of_max_le_left hn) O
  refine ⟨M₁, fun M₀ hM₀ => ?_⟩
  obtain ⟨κ₀, hκ₀⟩ := hM₁ M₀ hM₀
  refine ⟨κ₀, fun κ hκ Tw hTw S M hS' h1 h2 r hr => ?_⟩
  have hr' := Finset.mem_Icc.1 hr
  exact supercuspidalLocalValueAt_of_epsilon_constantAt hPG T gc g n O κ Tw S M r (by omega) (le_trans hr'.2 (le_of_max_le_right hn))
    (hκ₀ κ hκ Tw hTw S M hS' h1 h2 r hr)

end ArtinGaloisProofs.GammaEpsilonAtRamifiedPlaces

theorem ArtinGalois.AutomorphicHeckeAnalysis.EpsilonConstancyGeneric.onSd9J2_holds : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonConstancyGeneric.OnSd9J2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.EpsilonConstancyGeneric.OnSd9J2
  exact fun hPG hE => ArtinGaloisProofs.GammaEpsilonAtRamifiedPlaces.supercuspidalLocalValue_of_epsilon_constant hPG hE
