import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.StabiliserFiniteness
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open CategoryTheory CategoryTheory.Limits
def CompactOpenStabiliserTypeFPInfinity : Prop := ∀ (B : Base) (D : Datum B) (U : Subgroup (FiniteAdelicGL₁₁ D)) (g : FiniteAdelicGL₁₁ D), IsOpen (U : Set (FiniteAdelicGL₁₁ D)) →
  IsCompact (U : Set (FiniteAdelicGL₁₁ D)) → HasTorsionFreeLocalFactor U →
  ∃ (_ : IntegralDuality.FiniteFreeGroupRingResolution (arithmeticStabiliser D U g) PUnit) (nn : ℕ), ∀ (Λ N : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N]
    (ρ : Representation Λ (arithmeticStabiliser D U g) N) (j : ℕ), nn < j → Subsingleton (groupCohomology (Rep.of ρ) j)
def Lem5J : Prop := DoubleCosetSpaceFinite → ShapiroStabiliserDecomposition → CompactOpenStabiliserTypeFPInfinity → L5Hom2 → Lem5A
end ArtinGalois.Fam
