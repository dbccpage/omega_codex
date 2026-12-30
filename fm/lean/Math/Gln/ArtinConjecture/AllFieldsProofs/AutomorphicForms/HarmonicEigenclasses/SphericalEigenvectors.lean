import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicEigenclasses.Statement
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.Spherical.HarmonicVectors
set_option autoImplicit false
open NumberField
open scoped Classical Matrix Kronecker Matrix.Norms.Operator
open scoped ArtinGalois.ArchimedeanStandardDatum
noncomputable section
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
set_option maxHeartbeats 800000 in
theorem ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.sphericalHeckeOnHarmonic_holds : ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.SphericalHeckeOnHarmonic := by
  unfold ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.SphericalHeckeOnHarmonic
  intro Q _ Uw S A M i y hy t
  obtain ⟨⟨hy1, -⟩, hy2⟩ := hy
  have hz : ((M.l.ex : ℂ) / 2) = ((M.l.ex / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hc := M.cor
  rw [hz] at hc
  refine ArtinGaloisProofs.HarmonicUnramifiedEigenvectors.eig_all M.u M.hLev M.sph (x := M.l.ex / 2) ?_ M.eig hc (fun p => hy1 p trivial) (fun k => ?_) t
  · rw [show -(M.l.ex / 2) = -M.l.ex / 2 by ring]
    exact M.ha'
  · have h := (Submodule.mem_iInf _).1 hy2 k
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h
    exact h
