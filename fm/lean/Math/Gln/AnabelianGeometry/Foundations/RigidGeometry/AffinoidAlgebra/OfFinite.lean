import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.OfFiniteAndQuotient
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.Quotients
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem PA_of_L1_Fm (hL1 : L1) (hFm : FiniteOverTateAlgebra) : ModelPatchingStatement := by
  have hFd : IsUnitOfNonzeroOnDiscs := isUnitOfNonzeroOnDiscs_of hL1
  have hCw : AffinoidCharpolyRelation := affinoidCharpolyRelation_of (tateCharpolyWeierstrassRelation_of hL1 hFm) existsMulWithPolesAtCentres_holds
  have hNz : AffinoidNonzeroOnDiscs := affinoidNonzeroOnDiscs_of hFd hCw
  have hDv : AffinoidDivisibility := affinoidDivisibility_of hFd hNz hCw
  exact PA_of_Fd_Nz_Dv_Qt hFd hNz hDv (affinoidQuotients_of_divisibility hDv)
end PadicSections.G.LocalCurveModels
