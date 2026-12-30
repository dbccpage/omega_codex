import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicEigenclasses.SphericalEigenvectors
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicEigenvectors.Constituent
set_option autoImplicit false
open NumberField
open scoped Classical Matrix Kronecker Matrix.Norms.Operator
open scoped ArtinGalois.ArchimedeanStandardDatum
noncomputable section
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
set_option maxHeartbeats 800000 in
theorem ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.harmonicEigenvectorMem_holds : ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.HarmonicEigenvectorMem := by
  unfold ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.HarmonicEigenvectorMem
  intro _ Q _ Uw S A M i y hI hdeg hE
  have hz : ((M.l.ex : ℂ) / 2) = ((M.l.ex / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hc := M.cor
  rw [hz] at hc
  have hZ := ArtinGaloisProofs.EigenvalueSatakePieces.in_part M.u M.hLev M.sph (x := M.l.ex / 2)
    (by rw [show -(M.l.ex / 2) = -M.l.ex / 2 by ring]; exact M.ha') M.eig hc hI hE
  refine ⟨⟨fun p _ => hZ p, ?_⟩, ?_⟩
  · refine Submodule.mem_iInf _ |>.2 fun p => Submodule.mem_iInf _ |>.2 fun hp => ?_
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply]
    exact hdeg p hp
  · refine (Submodule.mem_iInf _).2 fun k => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    exact hI k
