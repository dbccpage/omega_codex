import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.FibreRepresentation
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.FrobeniusTraces
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.FermatFibre
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.FermatPointLifting
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.SymmetrisedLattice
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.Specialisation
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.SpecialisationWithLattices

open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace DworkFibreProperties
open SymmetrisedCharLattice
theorem hy : Hy := ⟨symmetrisedLatticeAutTrace_of_free₂ eigenProjectorBasicFacts_holds₂ symmetrisedLatticeFree_holds₂, latticeMatrixMultiplicativity_holds₂, lattice_matrix_continuity, dwork_cohomology_system_Qbar, pullback_lattice_statement_allRanks, fibre_galoisAction_statement_allRanks⟩
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1)
  (hD : T.DworkFibreRankHyp l hM n u j) (hF : T.FermatEigenspaceRanks₂ l j)
include hP hl hD
theorem rep : T.DworkFibreIsRep l hM n u j := f_rep hM j hy hP hl hD
theorem unr : T.DworkFibreUnramified l hM n u j := f_unr hM j hy hP hl hD
theorem frob : T.DworkFibreFrobenius l hM n u j := f_frob hM j hy hP hl hD dwork_lefschetz_number
theorem cris : T.DworkFibreCrystalline l hM n u j := f_cris hM j hy hP hl hD
theorem pol : T.DworkFibrePolarised l hM n u j := f_pol hM j hy hP hl hD (symmetrisedLatticePolarisation_of_basicFacts eigenProjectorBasicFacts_holds₂)
theorem dworkFibreRational_holds₂ : T.DworkFibreRational l hM n u j := f_rat hM j hy hP hl hD
theorem scale₃ : T.DworkFibreScaling l hM n u j := dwork_fibre_scaling_iso hy hP hl hD
theorem dworkZeroFibreMultiplicative_holds₂ : T.DworkZeroFibreMultiplicative l hM n u j := dworkZeroFibreMultiplicative_of_rank₂ hy hP hl hD
theorem v0R : T.DworkZeroFibreAgreesWithRep l hM n u j := dworkZeroFibreAgreesWithRep_of_rank hy hP hl hD
theorem v0c : T.DworkZeroFibreTwistIso l hM n u j := dworkZeroFibreTwistIso_of_rank hy hP hl hD
include hF
theorem eig' : T.FibreScalingEigenbasis l hM n u j := eig hy hP hl hF hD (symmetrisedLatticeEigenbasis_of_free eigenProjectorBasicFacts_holds₂ symmetrisedLatticeFree_holds₂ (symmetrisedLatticeAutTrace_of_free₂ eigenProjectorBasicFacts_holds₂ symmetrisedLatticeFree_holds₂))
theorem v0z : T.DworkZeroFibreScalingDiagonal l hM n u j := dworkZeroFibreScalingDiagonal_of_eigen hy hP hl hD (eig' hM j hP hl hD hF)
theorem fer (J : DworkFamily.Jac l j) (hJ : T.JacobiCharacterOnEigenlines l j J) : T.DworkFibreFermat l hM n u j J :=
  dwork_fermat_fibre_induced hy hP hl hD (eig' hM j hP hl hD hF) (rep hM j hP hl hD) hF J hJ
omit hD
theorem dwork_rank_fermat_fibre : T.FermatFibreRankVanishing l hM n u j := fermat_fibre_rank_vanishing hy hP hl hF
theorem dwork_rank_smooth_fibres : T.DworkFibreRankHyp l hM n u j := DworkGenericFibre.dwork_rank_vanishing_of_fermat_allRanks hM hP hl (dwork_rank_fermat_fibre hM j hP hl hF)
end DworkFibreProperties
end DworkFamily.DworkGeometryAllRanks
