import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.Statements.Defs
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.BoundaryCompactSupportCohomology
open ArtinGalois.Fam
variable {B : Base} (D : Datum B)
def blk (s : Finset ℕ) (a : Fin D.N) : ℕ := (s.filter fun c => c ≤ a.val).card
def StandardParabolic₂ (s : Finset ℕ) : Subgroup (GL (Fin D.N) D.K) :=
  Subgroup.closure {g | ∀ a b : Fin D.N, blk D s b < blk D s a → g.val a b = 0}
def Proper (s : Finset ℕ) : Prop := s.Nonempty ∧ ∀ c ∈ s, 1 ≤ c ∧ c < D.N
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
abbrev ParabolicCochains (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (s : Finset ℕ) : CochainComplex (ModuleCat R) ℕ :=
  groupCohomology.inhomogeneousCochains (Rep.of ((EquivariantFunctionsRep D U ρ).comp (StandardParabolic₂ D s).subtype))
abbrev ParabolicGroupCohomology (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (s : Finset ℕ) (i : ℕ) : ModuleCat R :=
  groupCohomology (Rep.of ((EquivariantFunctionsRep D U ρ).comp (StandardParabolic₂ D s).subtype)) i
abbrev ParabolicCohomologyLocalSystem (U : Subgroup (FiniteAdelicGL₁₁ D)) (σ : Representation R (GL (Fin D.N) D.K) M) (s : Finset ℕ) (i : ℕ) : ModuleCat R :=
  groupCohomology (Rep.of ((DiagonalInvariantFunctionsRep D U σ).comp (StandardParabolic₂ D s).subtype)) i
abbrev CompactSupportChains₂ (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) : ChainComplex (ModuleCat R) ℕ :=
  groupHomology.inhomogeneousChains (Rep.of (EquivariantFunctionsRep D U ρ))
abbrev CompactSupportCohomologyLevelRep (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (j : ℕ) : ModuleCat R :=
  groupHomology (Rep.of (EquivariantFunctionsRep D U ρ)) j
abbrev CompactSupportCohomologyGlobalRep (U : Subgroup (FiniteAdelicGL₁₁ D)) (σ : Representation R (GL (Fin D.N) D.K) M) (j : ℕ) : ModuleCat R :=
  groupHomology (Rep.of (DiagonalInvariantFunctionsRep D U σ)) j
def symmetricSpaceDim : ℕ := D.β + D.βs
end ArtinGalois.BoundaryCompactSupportCohomology
