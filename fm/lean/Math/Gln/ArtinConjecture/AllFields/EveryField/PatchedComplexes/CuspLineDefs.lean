import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.MultiplicityDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.NegligibleStrata
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
open Polynomial
variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {Λ L ι : Type} [CommRing Λ] [Algebra ℤ_[p] Λ] [Field L]

variable (S) in
def IsFixed : Prop := ∀ v ∈ S.primes, ∃ P, v = F.prime (.ofQ p P)

structure Datum.HasWt (y : Datum N Λ S) (k : F.Prime → Fin N → ℤ) : Prop where
  gap : ∀ v, Gal.Wild v → ∀ i j, i < j → if Gal.up v then k v j + 2 ≤ k v i else k v i + 2 ≤ k v j
  eq : ∀ v, Gal.Wild v → ∀ g : F.G, g.1 ∈ v.place.I → ∀ u : Λˣ, u = algebraMap ℤ_[p] Λ (F.ε g) → ∀ i, IsOfFinOrder (y.δ i (S.loc v.place g) / u ^ k v i)

def Eig.IsIrr (e : Eig N S Λ) : Prop := ∃ r : ArtinSoluble.MatRep F.G (Fin N) Λ, r.IsRep Λ (ArtinSoluble.pPlaces p) ∧
  (∃ c ≠ (0 : Λ), ∀ m, c • m ∈ Submodule.span Λ (Set.range r)) ∧ ∀ P v, v = F.prime (.ofQ p P) → v ∉ S.primes → e.hecke v = (r (Gal.frob v)).charpolyRev

def ActsBy {Y : ArtinAllFields.OperatorCalculus.Cx L} {k : ℤ} (V : Submodule L (Y.homology k)) (T : Y ⟶ Y) (θ : L) : Prop :=
  ∀ c ∈ V, (HomologicalComplex.homologyMap T k).hom c = θ • c

structure Datum.Versal (y : Datum N A S) (f : A →+* L) : Prop where
  regular : IsRegularLocalRing A
  perfect : ∀ a : A, ∃ b, ¬ IsUnit (a - b ^ p)
  lift : ∃ u, f u ≠ 0 ∧ ∀ (ι : ℤ_[p] →+* A) (l : Fin N → S.H →* Multiplicative ℤ_[p]) (η s : Tame S → Fin N → A), ∃ d : Derivation ℤ A A,
    (∀ i h, S.part {v | Gal.Wild v.1} h = h → d (y.δ i h) = u * ι (l i h).toAdd * y.δ i h) ∧ ∀ v i, d (y.η v i) = u * η v i ∧ d (y.s v i) = u * s v i

variable (F) in
def fixedPrimes : Set F.Prime := Set.range fun P => F.prime (.ofQ p P)

namespace Num
def Central (T : D.Ops N S R) : Prop := ∀ v, ∀ k, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (T i * Oper.hecke _ _ v k - Oper.hecke _ _ v k * T i).Null

def Spaced (k : F.Prime → Fin N → ℤ) : Prop := ∃ (a : ArtinSoluble.AlgebraicIntegers₃) (c m : ℕ), a.1 ∈ D.fld ∧ (∀ φ : ArtinSoluble.Qb →+* ℂ, (φ a).im = 0) ∧ 2 * F.d * N * c < m ∧
  (∀ q : Prop, ∃ P : ArtinSoluble.QPlace, Gal.Wild (F.prime (.ofQ p P)) ∧ (a ∈ P.ideal ↔ q)) ∧
  ∀ P v, v = F.prime (.ofQ p P) → Gal.Wild v → ∀ i, if a ∈ P.ideal then |k v i| ≤ c else (m : ℤ) ∣ k v i

variable (x : StageRingProduct R →+* L) (y : Datum N (StageRingProduct R) S) (t : F.Prime → L[X]) (k : ℤ)

def IsScalar (𝒜 : ℕ → Set (Pos D.K)) (T : D.Ops N S R) (θ : L) : Prop := ∀ k, ActsBy (D.heckePart (fixedPrimes F) (D.sop 𝒜 x y) t k) (D.sop 𝒜 x y T) θ

def ordinaryHeckePart : Submodule L ((D.patchedFlagComplex x ⊤ y).homology k) := D.heckePart (fixedPrimes F) (D.patchedOperatorEnd x ⊤ · y) t _

structure IsCuspAt : Prop where
  finite : ∀ 𝒜, 𝒜 = ⊥ ∨ 𝒜 = ⊤ → ∀ j, Module.Finite L ((D.patchedFlagComplex x 𝒜 y).homology j)
  last : IsGreatest {j | D.ordinaryHeckePart x y t j ≠ ⊥} k
  bound : |k| ≤ F.d * N ^ 2
  interior : Disjoint (D.ordinaryHeckePart x y t k) (LinearMap.ker (HomologicalComplex.homologyMap (D.ordinaryRestriction x y ⊤ ⊥) _).hom)
end Num

def Sees {K : Type} [Field K] [NumberField K] (X : Side p K) {T : Set (Pl K)} (δ : Fin N → (Af K)ˣ →* Λˣ) (t : Pl K → ℕ → Λ) (k : ℤ) (Z : Oper N Λ X T) (θ : Λ) : Prop :=
  ∃ (z : (functionChainComplex X T (X.principalSeriesAt Λ T δ) .univ).homology k) (f : (functionChainComplex X T (X.principalSeriesAt Λ T δ) .univ).opcycles k →ₗ[Λ] Λ),
    ∀ w : List (↥Tᶜ × ℕ), ∀ e ≤ 1, f ((HomologicalComplex.homologyMap (((w.map fun a : ↥Tᶜ × ℕ => Oper.hecke (N := N) (R := Λ) X T a.1 a.2).prod * Z ^ e).on (X.principalSeriesAt Λ T δ) .univ) _ ≫
      HomologicalComplex.homologyι _ _).hom z) = (w.map fun a => t a.1 a.2).prod * θ ^ e

end ArtinAllFields.EF.Sh
