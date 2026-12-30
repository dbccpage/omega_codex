import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Assembly
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.CuspFormInfinityType
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.CharacterParameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.DescentStep
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalReciprocity
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.InducedSupports
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.DeligneGammaFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PrescribedCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace DworkFamily

open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem bdClosed : TowerDescent₂ ∧ DescentFromBiquadraticCM ∧ QuadraticStepRamification ∧ NilpotentDescent ∧ Desc :=
  have h := LocalLanglandsCorrespondence.Top.coh
  have g : PolarisedDeformation.GaloisRepresentationAtSplitPlace := galois_representation_property_of h
  have O : TotallyRealFunctoriality.Open := LocalLanglandsCorrespondence.LocalLanglandsMain.op h
  have Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  bdAll (lifting_first_hypotheses_hold.de g) lifting_auxiliary_third_holds lifting_auxiliary_first_holds (lifting_first_hypotheses_hold.gt g) (lifting_auxiliary_second_of h) O.op4.op1.dn
    SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF AutomorphicTensorProduct.quad' PolarisedDeformation.flMain (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z)) I
    (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW (fun K _ h => PolarisedDeformation.fd_cm K h)
    BaseChangeAndInduction.Main.poleX O.op4.op3.X2' Z LocalLanglandsCorrespondence.M.rs
    (fun x _ k => let ⟨_, hs⟩ := Z x; LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.wc_ch_eq_chQ Z hs k)
    (fun _ _ _ cS cT e => CMBaseChange.cuspidal_support_eq_of_Wc_eq LocalLanglandsCorrespondence.galA (LocalLanglandsCorrespondence.galB LocalLanglandsCorrespondence.galA) Z cS cT e)
    (WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil) LocalLanglandsCorrespondence.M.rt SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis

theorem fontaineMazur_compatible_system : FontaineMazurCompatibleSystem₂ :=
  have b := bdClosed
  fontaineMazur_compatible_system_of_descent G.fam big2Main
    (automorphy_change_of_prime (AutomorphicTensorProduct.TensorProductFromCohomology.lifting_hypotheses_bundle_of LocalLanglandsCorrespondence.Top.coh) AutomorphicTensorProduct.TensorProductFromCohomology.UB_unitaryBaseChangeAscent AutomorphicTensorProduct.TensorProductFromCohomology.UB_unitaryBaseChangeDescent)
    b.2.2.2.2 b.1 b.2.1 b.2.2.1

theorem St.fontaineMazur_main : St.FontaineMazurSystemsOddPrimeRank :=
  St.compatibleSystemAutomorphy_of fontaineMazur_compatible_system T.lat T.cuspFormInfinitesimalChar_holds

end DworkFamily
