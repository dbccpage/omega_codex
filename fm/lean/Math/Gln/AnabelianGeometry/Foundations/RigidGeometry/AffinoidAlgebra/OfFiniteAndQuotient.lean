import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.Weierstrass.Charpoly
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.Nonvanishing
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.RiemannRochPolarBound
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem PA_of_L1_Fm_Qt (hL1 : L1) (hFm : FiniteOverTateAlgebra) (hQt : AffinoidQuotients) : ModelPatchingStatement := by
  have hFd : IsUnitOfNonzeroOnDiscs := isUnitOfNonzeroOnDiscs_of hL1
  have hCw : AffinoidCharpolyRelation := affinoidCharpolyRelation_of (tateCharpolyWeierstrassRelation_of hL1 hFm) existsMulWithPolesAtCentres_holds
  have hNz : AffinoidNonzeroOnDiscs := affinoidNonzeroOnDiscs_of hFd hCw
  exact PA_of_Fd_Nz_Dv_Qt hFd hNz (affinoidDivisibility_of hFd hNz hCw) hQt
end PadicSections.G.LocalCurveModels
