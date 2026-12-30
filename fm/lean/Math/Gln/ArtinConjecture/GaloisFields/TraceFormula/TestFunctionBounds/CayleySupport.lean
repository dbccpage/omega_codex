import Gln.ArtinConjecture.GaloisFields.TraceFormula.TestFunctionBounds.CayleyIntegrality
set_option autoImplicit false
open Matrix
open scoped Classical
namespace ArtinGalois.AutomorphicHeckeAnalysis.SupportNonzeroScalar
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.Fg

theorem cayley_support_holds : ArtinGalois.AutomorphicHeckeAnalysis.SupportNonzeroScalar.IntegralSupportOfNeZero := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SupportNonzeroScalar.IntegralSupportOfNeZero
  intro x N y z h2 hz hM hI p
  have h1 : ‖z‖ ≤ 1 := by
    simpa [ArtinGaloisProofs.CayleySupport.diag] using hM p.1.1 p.1.1
  have h3 : ‖z⁻¹‖ ≤ 1 := by
    have := hI p.1.1 p.1.1
    rwa [ArtinGaloisProofs.CayleySupport.inv_diag y z hz] at this
  have hz1 : ‖z‖ = 1 := by
    rw [norm_inv] at h3
    exact le_antisymm h1 ((inv_le_one₀ (norm_pos_iff.2 hz)).1 h3)
  refine ArtinGaloisProofs.CayleySupport.integral y h2 (fun i j => ?_) p
  simpa [hz1] using hM i j

end ArtinGalois.AutomorphicHeckeAnalysis.SupportNonzeroScalar
