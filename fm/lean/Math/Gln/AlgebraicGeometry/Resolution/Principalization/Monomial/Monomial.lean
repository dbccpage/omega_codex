import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.OneStep
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

section Combinatorics

variable {Y : Scheme.{u}}

def interIdeal (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) : Y.IdealSheafData :=
  ⨆ j ∈ J, L.get j

@[simp]
theorem interIdeal_eq (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) :
    interIdeal L J = ⨆ j ∈ J, L.get j := rfl

def components (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) : Set (Set ↥Y) :=
  {C | IsIrreducible C ∧ C ⊆ ((interIdeal L J).support : Set ↥Y) ∧
    ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ ((interIdeal L J).support : Set ↥Y) → C' = C}

open Classical in
def orderAlong (I : Y.IdealSheafData) (C : Set ↥Y) : ℕ∞ :=
  if h : IsIrreducible C then orderAt I h.genericPoint else 0

def IsCandidate (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) (r : ℕ)
    (J : Finset (Fin L.length)) (C : Set ↥Y) : Prop :=
  J.card = r ∧ C ∈ components L J ∧ (m : ℕ∞) ≤ orderAlong I C

def minLevel (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y), IsCandidate I m L r J C}

def maxOrder (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ∞ :=
  ⨆ (J : Finset (Fin L.length)) (C : Set ↥Y)
    (_ : IsCandidate I m L (minLevel I m L) J C), orderAlong I C

def IsBest (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) : Prop :=
  ∃ C : Set ↥Y, IsCandidate I m L (minLevel I m L) J C ∧ orderAlong I C = maxOrder I m L

def encodeFinset {n : ℕ} (J : Finset (Fin n)) : ℕ :=
  ∑ j ∈ J, 2 ^ (n - 1 - (j : ℕ))

def maxCode (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ :=
  sSup {c : ℕ | ∃ J : Finset (Fin L.length), IsBest I m L J ∧ encodeFinset J = c}

open Classical in
def chosenIndices (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) :
    Finset (Fin L.length) :=
  if h : ∃ J : Finset (Fin L.length), IsBest I m L J ∧ encodeFinset J = maxCode I m L then
    h.choose
  else ∅

def centerSet (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : Set ↥Y :=
  ⋃₀ {C : Set ↥Y |
    IsCandidate I m L (minLevel I m L) (chosenIndices I m L) C ∧ orderAlong I C = maxOrder I m L}

def sublocusIdeal {V : Scheme.{u}} (ι : V ⟶ Y) (S : Set ↥V) (hS : IsOpen S) : Y.IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (AlgebraicGeometry.Scheme.Opens.ι (X := V) ⟨S, hS⟩ ≫ ι)

open Classical in
def centerIdeal (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : Y.IdealSheafData :=
  if h : minLevel I m L ≠ 0 ∧
      IsOpen (⇑(interIdeal L (chosenIndices I m L)).subschemeι.base ⁻¹' centerSet I m L) then
    sublocusIdeal (interIdeal L (chosenIndices I m L)).subschemeι
      (⇑(interIdeal L (chosenIndices I m L)).subschemeι.base ⁻¹' centerSet I m L) h.2
  else ⊤

end Combinatorics

namespace MarkedBlowupData

section Algorithm

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def topCenter (d : MarkedBlowupData p I m E) : (d.obj d.length).IdealSheafData :=
  centerIdeal (d.ideal d.length) m (d.boundary d.length)

def MonomialDef1 (d : MarkedBlowupData p I m E) : Prop :=
  topCenter d ≠ ⊤ ∧
  AlgebraicGeometry.Smooth ((topCenter d).subschemeι ≫ d.proj d.length ≫ p) ∧
  CoordinatesDef1 (d.proj d.length ≫ p) (topCenter d) (d.boundary d.length) ∧
  (((topCenter d).support : Set ↥(d.obj d.length)) ⊆ coSupport (d.ideal d.length) m) ∧
  (∃ B : (blowup (topCenter d)).IdealSheafData,
    ((topCenter d).comap (blowup.proj (topCenter d))) ^ m * B =
      (d.ideal d.length).comap (blowup.proj (topCenter d)))

open Classical in
def monomialStep (hinv : IsoInvariance.{u}) (d : MarkedBlowupData p I m E) :
    MarkedBlowupData p I m E :=
  if h : MonomialDef1 d then
    d.concat
      (oneStep (d.proj d.length ≫ p) (d.ideal d.length) m (d.boundary d.length)
        (topCenter d) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) hinv
  else d

def monomialIterate (hinv : IsoInvariance.{u}) (d : MarkedBlowupData p I m E) :
    ℕ → MarkedBlowupData p I m E
  | 0 => d
  | (n + 1) => monomialStep hinv (monomialIterate hinv d n)

theorem monomialIterate_zero (hinv : IsoInvariance.{u}) (d : MarkedBlowupData p I m E) :
    monomialIterate hinv d 0 = d := rfl

theorem monomialIterate_succ (hinv : IsoInvariance.{u}) (d : MarkedBlowupData p I m E) (n : ℕ) :
    monomialIterate hinv d (n + 1) = monomialStep hinv (monomialIterate hinv d n) := rfl

def Stalls (hinv : IsoInvariance.{u}) (d : MarkedBlowupData p I m E) (n : ℕ) : Prop :=
  (monomialIterate hinv d (n + 1)).length = (monomialIterate hinv d n).length

end Algorithm

end MarkedBlowupData

section Seq

variable {k : Type u} [Field k] {X : Scheme.{u}}

def monomialSeq (hinv : IsoInvariance.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) : MarkedBlowupData p I m E :=
  MarkedBlowupData.monomialIterate hinv (emptyMarkedData p I m E)
    (sInf {n : ℕ | MarkedBlowupData.Stalls hinv (emptyMarkedData p I m E) n})

end Seq

def monomialPrincipalization (hinv : IsoInvariance.{u}) : Principalization.{u} :=
  fun T => (monomialSeq hinv T.structMap T.ideal T.mult T.boundary).toMarkedSeq

theorem monomialPrincipalization_apply (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u}) :
    monomialPrincipalization hinv T =
      (monomialSeq hinv T.structMap T.ideal T.mult T.boundary).toMarkedSeq := rfl

end Hironaka

end
