import Gln.ArtinConjecture.GaloisFields.Statements.Germs.Lattice
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.InertiaProjectorUpToConjugation ArtinGalois.JetResidueLattice
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.JetResidueLattice

def ConjugateToLimitAtPoint (U : At) {A : Type} [CommRing A] [IsLocalRing A] [Algebra U.S.E A] (x : A →ₐ[U.S.E] U.S.E)
    (ρ : (ℕ → G) → GL (Fin U.B.p) A) : Prop :=
  ∃ Y : GL (Fin U.B.p) (Ql U.B.p), ∀ g ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F), ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ a b,
    ‖(Y.val * ((ρ g).val.map fun y => ((x y : U.S.E) : Ql U.B.p)) * (Y⁻¹).val) a b -
      (((U.r₀ (g n)).val a b : OE U.S.E) : Ql U.B.p)‖ ≤ ((U.B.p : ℝ)⁻¹) ^ j

def ResidueQ : Prop := ∀ (U : At) (V : GermData U), FieldsAt U → Jets U V fun A _ _ _ π => ∀ ρ, IsRhoOf U V π ρ →
  ∀ x : A →ₐ[U.S.E] U.S.E, ConjugateToLimitAtPoint U x ρ

def ResidueDown : Prop := ∀ (U : At) (V : GermData U), FieldsAt U → Jets U V fun A _ _ _ π => ∀ ρ, IsRhoOf U V π ρ →
  (∀ x : A →ₐ[U.S.E] U.S.E, ConjugateToLimitAtPoint U x ρ) → ∃ X : GL (Fin U.B.p) A, RedAt U fun s => X * ρ s * X⁻¹

def ResAsm : Prop := ResidueQ → ResidueDown → Residue

end ArtinGalois.JetResidueLattice
