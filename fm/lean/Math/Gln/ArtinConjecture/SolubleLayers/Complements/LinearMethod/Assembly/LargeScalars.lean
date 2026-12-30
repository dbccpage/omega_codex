import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Assembly.Part04
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.LinearType
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace ArtinSoluble
theorem L.Partner.toB_proof : type_of% (@_root_.ArtinSoluble.L.Partner.toB_type _) := by
  have h : ArtinGalois.ContinuousJetModels₂.LargeFieldHypothesesOfContinuousJets ∧ ArtinGalois.Fam.DescentsExistUnique := by chain% [
    ArtinSoluble.X.Clozel.a2i, ArtinSoluble.X.D9.LevDn_holds, ArtinSoluble.X.D9.LevUp_holds, ArtinSoluble.X.D9.isotypicOfSameSpace_holds,
    ArtinSoluble.X.D9.existsSphericalCuspVector_of, ArtinSoluble.X.d8.X2_holds, ArtinSoluble.X.d9.CenParC_holds, ArtinSoluble.X.d9.ideleNorm_holds,
    ArtinSoluble.X.d9.complexParameter_rank_one, ArtinGalois.CuspidalCohomologyInputs.cuspidal_eigensystem_not_sum, ArtinGalois.CuspidalCohomologyInputs.cuspidalCohomologyInputsAll_holds, ArtinGalois.Fam.F8B_hk2.heckeCharTrivialOfAlmostAll_holds,
    ArtinGalois.Fam.F8B_hk2.n_j2_holds, ArtinGalois.Fam.F8B_hk2.n_j4_holds, ArtinGalois.Fam.FAsmB.basicConclusionOfAutomorphicInputs_holds, ArtinGalois.Fam.FAsmD.automorphicInputsOfCited_holds,
    ArtinGalois.Fam.inUnr_holds, ArtinGalois.Fam.toralParameterOfSupportToral_holds, ArtinGalois.Fam.l3b_holds, ArtinGalois.Fam.heckeCharOfUnramifiedAlmostEverywhere_holds,
    ArtinGalois.Fam.strong_multiplicity_one_holds, ArtinGalois.Fam.n_InTor_holds, ArtinGalois.Fam.n_InTw_holds, ArtinGalois.Fam.localParametersOfSameSpace_holds,
    ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds, ArtinGalois.Fam.uniqueComplexParameter_holds, ArtinGalois.Fam.splitSupp_holds, ArtinGalois.Fam.suppTor_holds,
    ArtinGalois.ContinuousJetModels₂.largeFieldHypothesesOfContinuousJets_holds]
  intro C hF hM
  exact h.1 C hF h.2 hM
theorem _root_.ArtinSoluble.L.Partner.toB : type_of% (@_root_.ArtinSoluble.L.Partner.toB_type _) := @_root_.ArtinSoluble.L.Partner.toB_proof

end ArtinSoluble
