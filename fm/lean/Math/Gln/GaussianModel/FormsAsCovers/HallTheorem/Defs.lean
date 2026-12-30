import Gln.GaussianModel.Ramanujan.Field.Spaces.Functor
import Gln.GaussianModel.Ramanujan.Pigeonhole.Defs

namespace FormsAsCovers.Hall

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent

def ActsOn {R : Type} [OpField R] {C : Type*} [Category C] [Preadditive C] {X Y : C} (ρ : R →+* End X) (ρ' : R →+* End Y) (S : Set Site)
    (φ : X ⟶ Y) : Prop := ∀ x : R, Lies Sᶜ x → ρ x ≫ φ = φ ≫ ρ' x

structure Affine (R ι : Type) where
  const : R
  terms : List (R × ι × R)

def Affine.eval {R ι : Type} {A : Type*} [Ring R] [Ring A] (E : Affine R ι) (ρ : R →+* A) (φ : ι → A) : A :=
  ρ E.const + (E.terms.map fun t => ρ t.1 * φ t.2.1 * ρ t.2.2).sum

end FormsAsCovers.Hall
