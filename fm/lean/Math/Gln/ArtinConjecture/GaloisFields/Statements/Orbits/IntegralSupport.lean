import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.IdentityOrbitFactorization
set_option autoImplicit false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SupportNonzeroScalar
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.Fg

def IntegralSupportOfNeZero : Prop := ∀ (x : LocalCorrespondence.LF) (N : ℕ) (y : QL.Tri N → x.K) (z : x.K), ‖(2 : x.K)‖ = 1 → z ≠ 0 →
  (∀ i j, ‖(z • ((QL.uT0 y)⁻¹ * QL.uT0 (-y))) i j‖ ≤ 1) → (∀ i j, ‖(z • ((QL.uT0 y)⁻¹ * QL.uT0 (-y)))⁻¹ i j‖ ≤ 1) →
  ∀ p, ‖y p‖ ≤ 1
end ArtinGalois.AutomorphicHeckeAnalysis.SupportNonzeroScalar
