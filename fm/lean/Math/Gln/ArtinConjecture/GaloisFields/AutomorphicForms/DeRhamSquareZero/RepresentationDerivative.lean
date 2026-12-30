import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.DifferentialSquareZero
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamSquareZero.RepresentationBracket
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
namespace ArtinGaloisProofs.DerivedRepresentationFderiv
open ArtinGaloisProofs.DerivedRepresentationSecondOrder

theorem dRho_fderiv {B : Base} (D : Datum B) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (Z : ComplexLieAlgebraCoordinates D) (v : V) (ℓ : Module.Dual ℂ V)
    (H : InfiniteCoordinateSpace D → ℂ) (hH : ∀ k, ℓ (ρi k v) = H (ev D k)) (hs : ∀ k, ContDiffAt ℂ 2 H (ev D k)) :
    dRho D ρi Z v ℓ = fderiv ℂ H (ev D 1) (mz D Z 1) := by
  simpa [dRho_eq] using (hasDerivAt_matrix_coefficient_eg D ρi Z v ℓ H hH hs 1).deriv

end ArtinGaloisProofs.DerivedRepresentationFderiv

open ArtinGaloisProofs.DerivedRepresentationSecondOrder ArtinGaloisProofs.DerivedRepresentationFderiv in
theorem ArtinGalois.HarmonicFormComparison.derivedRepBilinearBracket_holds : ArtinGalois.HarmonicFormComparison.DerivedRepBilinearBracket := by
  unfold ArtinGalois.HarmonicFormComparison.DerivedRepBilinearBracket
  intro B D j V _ _ σ ρi h
  obtain ⟨h1, h2, h3, h4⟩ := ArtinGalois.HarmonicFormComparison.derivedRepBracket_holds D j σ ρi h
  refine ⟨h1, h2, h3, fun Z Z' v ℓ => ?_, fun Z c v ℓ => ?_, h4⟩
  · obtain ⟨H, hH, hs⟩ := coeff_smooth D j σ ρi h v ℓ
    rw [dRho_fderiv D ρi _ v ℓ H hH hs, dRho_fderiv D ρi _ v ℓ H hH hs, dRho_fderiv D ρi _ v ℓ H hH hs,
      ← map_add]
    congr 1
    funext ι a b
    simp [mz, Pi.add_apply]
  · obtain ⟨H, hH, hs⟩ := coeff_smooth D j σ ρi h v ℓ
    rw [dRho_fderiv D ρi _ v ℓ H hH hs, dRho_fderiv D ρi _ v ℓ H hH hs, ← smul_eq_mul, ← map_smul]
    congr 1
    funext ι a b
    simp [mz, Pi.smul_apply]
