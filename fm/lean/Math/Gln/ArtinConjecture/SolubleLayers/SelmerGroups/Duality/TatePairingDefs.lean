import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs

noncomputable section

namespace ArtinSoluble.Tate

variable {p : ℕ} {K : Subgroup (𝔾 p)} {w : Place p}

abbrev Loc (K : Subgroup (𝔾 p)) (w : Place p) : Type := ↥(w.D ⊓ K)

abbrev toK : Loc K w →* K := Subgroup.inclusion inf_le_right

abbrev loc {X : Type} (w : Place p) (h : K → X) : Loc K w → X := fun g => h (toK g)

open Classical in
def toD (g : K) : Loc K w := if h : ↑g ∈ w.D then ⟨g, h, g.2⟩ else 1

variable (A : Type) {R X M ι : Type} [CommRing A] [CommRing R] [Algebra A R] [AddCommGroup X] [Module A X]
  [AddCommGroup M] [Module A M] [Module R M] [Fintype ι] [DecidableEq ι]

abbrev _root_.ArtinSoluble.MatRep.loc (ρ : MatRep K ι R) (w : Place p) : MatRep (Loc K w) ι R := ρ.res inf_le_right

abbrev _root_.ArtinSoluble.MatRep.localOneCocycles (ρ : MatRep K ι R) (w : Place p) : Submodule R (Loc K w → ι → R) :=
  contCocycles A (ρ.loc w).lin ∅

abbrev _root_.ArtinSoluble.MatRep.localOneCoboundaries (ρ : MatRep K ι R) (w : Place p) : Submodule R (Loc K w → ι → R) :=
  LinearMap.range (cobd (ρ.loc w).lin)

variable [Fact p.Prime]

def dinv (c : Loc K w → Loc K w → X) : X := Dual.inv w fun a b : K => c (toD a) (toD b)

variable (X) in
def Killed (n : ℕ) : Prop := ∀ r ∈ Ring.jacobson A ^ n, ∀ x : X, r • x = 0

def HasInv (c : Loc K w → Loc K w → X) (x : X) : Prop :=
  ∀ (Y : Type) [AddCommGroup Y] [Module A Y] (f : X →ₗ[A] Y) (n : ℕ), Killed A Y n → dinv (fun a b => f (c a b)) = f x

def localInvariantCoeff (c : Loc K w → Loc K w → X) : X :=
  (Classical.epsilon (HasInv A fun a b =>
    (⟨c a b, Submodule.subset_span ⟨(a, b), rfl⟩⟩ : Submodule.span A (Set.range (Function.uncurry c))))).1

def cup {G : Type} [Mul G] (h : G → ι → M) (h' : G → ι → R) (a b : G) : M := ∑ i, (h' (a * b) - h' a) i • h a i

def pair (h : Loc K w → ι → M) (h' : Loc K w → ι → R) : M := localInvariantCoeff A (cup h h')

end ArtinSoluble.Tate
