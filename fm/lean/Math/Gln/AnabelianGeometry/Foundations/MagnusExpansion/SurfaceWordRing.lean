import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.Defs
import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation

namespace PadicSections
namespace MagnusFiltration

open Classical

abbrev SL (g : ℕ) := Fin g × Bool

def freeAlgebraWord {R : Type} [CommSemiring R] {X : Type} (e : List X) : FreeAlgebra R X :=
  (e.map (FreeAlgebra.ι R)).prod

noncomputable def wordCoeff {R : Type} [CommSemiring R] {X : Type} (c : FreeAlgebra R X)
    (e : List X) : R :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid c).coeff (FreeMonoid.ofList e)

def standardSymplecticElement (R : Type) [CommRing R] (g : ℕ) : FreeAlgebra R (SL g) :=
  ∑ i : Fin g, (FreeAlgebra.ι R (i, true) * FreeAlgebra.ι R (i, false) -
    FreeAlgebra.ι R (i, false) * FreeAlgebra.ι R (i, true))

def truncatedInvOneAdd {A : Type} [Ring A] (n : ℕ) (a : A) : A := ∑ k ∈ Finset.range n, (-a) ^ k

def truncatedSurfaceRelator (g n : ℕ) : FreeAlgebra ℤ (SL g) :=
  (List.ofFn fun i : Fin g => (1 + FreeAlgebra.ι ℤ (i, true)) * (1 + FreeAlgebra.ι ℤ (i, false)) *
    truncatedInvOneAdd n (FreeAlgebra.ι ℤ (i, true)) * truncatedInvOneAdd n (FreeAlgebra.ι ℤ (i, false))).prod

def SurfaceTruncRel (p g w n : ℕ) : FreeAlgebra ℤ (SL g) → FreeAlgebra ℤ (SL g) → Prop :=
  fun a b => (b = 0 ∧ ∃ (k : ℕ) (e : List (SL g)), n ≤ k + w * e.length ∧
    a = (p : FreeAlgebra ℤ (SL g)) ^ k * freeAlgebraWord e) ∨ (a = truncatedSurfaceRelator g n ∧ b = 1)

abbrev SurfaceWordRing (p g w n : ℕ) : Type := RingQuot (SurfaceTruncRel p g w n)

noncomputable def SurfaceWordRing.mk (p g w n : ℕ) : FreeAlgebra ℤ (SL g) →+* SurfaceWordRing p g w n :=
  RingQuot.mkRingHom (SurfaceTruncRel p g w n)

noncomputable def SurfaceMagnusStep (p g w : ℕ) {F : Type} [Group F] [TopologicalSpace F] (x : SL g → F)
    (n : ℕ) : Subgroup F :=
  ⨅ (φ : F →* (SurfaceWordRing p g w n)ˣ) (_ : IsOpen (φ.ker : Set F))
    (_ : ∀ i, ((φ (x i) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) = 1 + SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)),
    φ.ker

def HasCoeffWeightGe (p w m : ℕ) {X : Type} (c : FreeAlgebra ℤ X) : Prop :=
  ∀ e : List X, (p : ℤ) ^ (m - w * e.length) ∣ wordCoeff c e

noncomputable def freeAlgebraReduction (p : ℕ) {X : Type} (c : FreeAlgebra ℤ X) : FreeAlgebra (ZMod p) X :=
  FreeAlgebra.lift ℤ (fun i => FreeAlgebra.ι (ZMod p) i) c

noncomputable def leadingPartModP (p w m : ℕ) {X : Type} (c : FreeAlgebra ℤ X) : FreeAlgebra (ZMod p) X :=
  ∑ e ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid c).coeff.support.filter
      (fun e => w * (FreeMonoid.toList e).length ≤ m),
    ((wordCoeff c (FreeMonoid.toList e) / (p : ℤ) ^ (m - w * (FreeMonoid.toList e).length) : ℤ) :
      ZMod p) • freeAlgebraWord (FreeMonoid.toList e)

noncomputable def letterCombination (p : ℕ) [Fact p.Prime] {X : Type} [Fintype X] (v : X → ℤ_[p]) :
    FreeAlgebra (ZMod p) X :=
  ∑ i, PadicInt.toZMod (v i) • FreeAlgebra.ι (ZMod p) i

def SHomog {X : Type} (n : ℕ) (c : FreeAlgebra ℤ X) : Prop :=
  ∀ e : List X, e.length ≠ n → wordCoeff c e = 0

def SAddSq (p : ℕ) {X : Type} (c : FreeAlgebra ℤ X) : Prop :=
  ∀ (R : Type) [Ring R], ((p : R) ^ 2 = 0) → ∀ s t : X → R, (∀ i j, Commute (s i) (t j)) →
    FreeAlgebra.lift ℤ (s + t) c = FreeAlgebra.lift ℤ s c + FreeAlgebra.lift ℤ t c

def IsUniversalSymplecticQuotient (p g : ℕ) {A : Type} [Ring A] [Algebra (ZMod p) A]
    (ψ : FreeAlgebra (ZMod p) (SL g) →ₐ[ZMod p] A) : Prop :=
  Function.Surjective ψ ∧ ψ (standardSymplecticElement (ZMod p) g) = 0 ∧
  ∀ (B : Type) [Ring B] [Algebra (ZMod p) B] (χ : FreeAlgebra (ZMod p) (SL g) →ₐ[ZMod p] B),
    χ (standardSymplecticElement (ZMod p) g) = 0 → ∃ χ' : A →ₐ[ZMod p] B, ∀ c, χ' (ψ c) = χ c

noncomputable def SurfaceMagnusSymbol (p g w : ℕ) {F : Type} [Group F] [TopologicalSpace F] (x : SL g → F)
    {A : Type} [Ring A] [Algebra (ZMod p) A] (ψ : FreeAlgebra (ZMod p) (SL g) →ₐ[ZMod p] A)
    (m : ℕ) (f : F) : A :=
  if h : ∃ c : FreeAlgebra ℤ (SL g), HasCoeffWeightGe p w m c ∧
      ∀ φ : F →* (SurfaceWordRing p g w (m + 1))ˣ, IsOpen (φ.ker : Set F) →
        (∀ i, ((φ (x i) : (SurfaceWordRing p g w (m + 1))ˣ) : SurfaceWordRing p g w (m + 1)) =
          1 + SurfaceWordRing.mk p g w (m + 1) (FreeAlgebra.ι ℤ i)) →
        ((φ f : (SurfaceWordRing p g w (m + 1))ˣ) : SurfaceWordRing p g w (m + 1)) = 1 + SurfaceWordRing.mk p g w (m + 1) c
  then ψ (leadingPartModP p w m h.choose) else 0

end MagnusFiltration
end PadicSections
