import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable (U : Ultrafilter ℕ) {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

def Std (g : ℤ) : Prop :=
  ∀ i, IsAlgClosed (k i) ∧ B.IsFunField (k i) (L i) ∧ B.IsGenus (k i) (L i) g

def A1 : Prop :=
  ∃ S : IntermediateField (UP U k) (UP U L), (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U

variable {U}

def A2 (S : IntermediateField (UP U k) (UP U L)) (g : ℤ) : Prop :=
  B.IsFunField (UP U k) S ∧ B.IsGenus (UP U k) S g

def limitPlaceSet (P : ∀ i, B.HPlace (k i) (L i)) : Set (UP U L) :=
  {x | ∃ f : ∀ i, L i, mk U f = x ∧ (∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ), functionDegree₂ (k i) (L i) (f i) ≤ N) ∧
    ∀ᶠ i in (U : Filter ℕ), f i ∈ (P i).1}

def A3 (S : IntermediateField (UP U k) (UP U L)) (pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S) :
    Prop :=
  (∀ P (x : S), x ∈ (pl P).1 ↔ (x : UP U L) ∈ limitPlaceSet (U := U) P) ∧ Function.Surjective pl ∧
    ∀ P Q, pl P = pl Q ↔ ∀ᶠ i in (U : Filter ℕ), P i = Q i

def divAt {r : ℕ} (P : Fin r → ∀ i, B.HPlace (k i) (L i)) (n : Fin r → ℤ) (i : ℕ) : B.HDiv (k i) (L i) :=
  ∑ j, Finsupp.single (P j i) (n j)

def divLim {S : IntermediateField (UP U k) (UP U L)} (pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S)
    {r : ℕ} (P : Fin r → ∀ i, B.HPlace (k i) (L i)) (n : Fin r → ℤ) : B.HDiv (UP U k) S :=
  ∑ j, Finsupp.single (pl (P j)) (n j)

def A4 (S : IntermediateField (UP U k) (UP U L)) (pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S) :
    Prop :=
  ∀ (r : ℕ) (P : Fin r → ∀ i, B.HPlace (k i) (L i)) (n : Fin r → ℤ),
    (∀ x : S, x ∈ B.LSp (divLim pl P n) ↔
      ∃ f : ∀ i, L i, mk U f = (x : UP U L) ∧ ∀ᶠ i in (U : Filter ℕ), f i ∈ B.LSp (divAt P n i)) ∧
    ∀ d : ℕ, (∀ᶠ i in (U : Filter ℕ), Module.finrank (k i) (B.LSp (divAt P n i)) = d) →
      Module.finrank (UP U k) (B.LSp (divLim pl P n)) = d

variable (U)

def PartA (g : ℤ) : Prop :=
  Std (k := k) (L := L) g → ∃ (S : IntermediateField (UP U k) (UP U L))
    (pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S),
    (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U ∧ A2 S g ∧ A3 S pl ∧ A4 S pl

structure LeavesA (g : ℤ) : Prop where
  a1 : Std (k := k) (L := L) g → A1 (k := k) (L := L) U
  a2 : Std (k := k) (L := L) g → ∀ S : IntermediateField (UP U k) (UP U L),
    (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U → A2 S g
  a3 : Std (k := k) (L := L) g → ∀ S : IntermediateField (UP U k) (UP U L),
    (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U → ∃ pl, A3 S pl
  a4 : Std (k := k) (L := L) g → ∀ S : IntermediateField (UP U k) (UP U L),
    (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U → ∀ pl, A3 S pl → A4 S pl

theorem partA_of_leaves {g : ℤ} (h : LeavesA (k := k) (L := L) U g) : PartA (k := k) (L := L) U g := by
  intro hs
  obtain ⟨S, hS⟩ := h.a1 hs
  obtain ⟨pl, hpl⟩ := h.a3 hs S hS
  exact ⟨S, pl, hS, h.a2 hs S hS, hpl, h.a4 hs S hS pl hpl⟩

end UltralimitFunctionField
end G
end PadicSections
