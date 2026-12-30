import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.LinearFormCoefficients
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}
theorem P1.nonempty (S : SmallScheme₂) : Nonempty (P1 S) := P1.nonempty' S
theorem P1.bc (Q : P1 S) {S' P' : SmallScheme₂} {p' : P' ⟶ S'} {g' : P' ⟶ Q.P} {g : S' ⟶ S} (sq : IsPullback g' p' Q.p g) :
    ∃ (Q' : P1 S') (e : Q'.P = P') (a : Q'.A ⟶ Q.A) (a' : Q'.A' ⟶ Q.A'), eqToHom e ≫ p' = Q'.p ∧
      IsPullback a Q'.j Q.j (eqToHom e ≫ g') ∧ IsPullback a' Q'.j' Q.j' (eqToHom e ≫ g') ∧
      fn a Q.t = Q'.t ∧ fn a' Q.t' = Q'.t' := Q.bc' sq
theorem P1.exists_inf (Q : P1 S) : ∃ i : S ⟶ Q.P, i ≫ Q.p = 𝟙 S ∧ IsClosedImmersion i ∧
    Set.range i = (Set.range Q.j)ᶜ := Q.exists_inf'
theorem IsProj.isProper {R : Type} [CommRing R] {f : X ⟶ Sp R} (hf : IsProj f) : IsProper f := hf.isProper'
theorem IsProj.bc {R R' : Type} [CommRing R] [CommRing R'] {f : X ⟶ Sp R} (hf : IsProj f) (φ : R →+* R') {X' : SmallScheme₂}
    {f' : X' ⟶ Sp R'} {g' : X' ⟶ X} (sq : IsPullback g' f' f (specMapOfRingHom₂ φ)) : IsProj f' := hf.bc' φ sq
attribute [local instance] MvPolynomial.gradedAlgebra in
abbrev PP (R : Type) [CommRing R] (M : ℕ) : SmallScheme₂ := Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)
theorem isFinite_projSpace_zero (R : Type) [CommRing R] : IsFinite (ProjSpace.π R 0) := projSpace_zero_isFinite R
theorem exists_mu (R : Type) [CommRing R] (M : ℕ) (Q : P1 (PP R M)) : ∃ μ : Q.P ⟶ PP R (M + 1),
    IsFinite μ ∧ Surjective μ ∧ μ ≫ ProjSpace.π R (M + 1) = Q.p ≫ ProjSpace.π R M := exists_surjective_mulLinearForm_morphism R M Q
end EtaleCohomologyTheory
