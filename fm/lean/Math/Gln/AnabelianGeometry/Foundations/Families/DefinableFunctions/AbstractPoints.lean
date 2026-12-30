import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.WeightedAbstractCalculus

noncomputable section

namespace PadicSections
namespace G
namespace HR

variable (A : FrobeniusPointData) (n : ℕ)

abbrev CuspOrPoint (i : A.I) : Type := Fin n ⊕ A.Pt i

abbrev PointWithPlaces (r N : ℕ) : Type := (x : PointTupleWithDegree A r) × (Fin N → CuspOrPoint A n x.1)

def frA (i : A.I) (d : ℕ) : Equiv.Perm (CuspOrPoint A n i) := Equiv.sumCongr 1 (A.fr i d)

def FixedPointsWithPlaces (r N : ℕ) : Set (PointWithPlaces A n r N) :=
  {t | t.1 ∈ AXs A r ∧ ∀ j, frA A n t.1.1 t.1.2.1 (t.2 j) = t.2 j}

def labelledCuspOrPoint {r : ℕ} (x : PointTupleWithDegree A r) (la : Fin n ⊕ Fin r) : CuspOrPoint A n x.1 := Sum.elim Sum.inl (Sum.inr ∘ x.2.2) la

def prependLabelledPlace {r N : ℕ} (la : Fin n ⊕ Fin r) (t : PointWithPlaces A n r N) : PointWithPlaces A n r (N + 1) :=
  ⟨t.1, Fin.cons (labelledCuspOrPoint A n t.1 la) t.2⟩

def lastPointToFirstPlace {r N : ℕ} (t : PointWithPlaces A n (r + 1) N) : PointWithPlaces A n r (N + 1) :=
  ⟨⟨t.1.1, t.1.2.1, fun j => t.1.2.2 j.castSucc⟩, Fin.cons (Sum.inr (t.1.2.2 (Fin.last r))) t.2⟩

variable (RR : (r : ℕ) → Subring (PointTupleWithDegree A r → UnitsGroupRing₂))

def AdmissibleFunctionsWithPlaces : (N r : ℕ) → Set (PointWithPlaces A n r N → UnitsGroupRing₂)
  | 0, r => {e | ∃ e' ∈ RR r, ∀ t : PointWithPlaces A n r 0, t.1 ∈ AXs A r → e t = e' t.1}
  | N + 1, r => {e | (∀ la, (fun t => e (prependLabelledPlace A n la t)) ∈ AdmissibleFunctionsWithPlaces N r) ∧
      (fun t => e (lastPointToFirstPlace A n t)) ∈ AdmissibleFunctionsWithPlaces N (r + 1)}

def extA {r N k : ℕ} (t : PointWithPlaces A n r N) (j : ℕ) (y : Fin k → CuspOrPoint A n t.1.1) : PointWithPlaces A n r (N + k) :=
  ⟨⟨t.1.1, t.1.2.1 * j, t.1.2.2⟩, Fin.append t.2 y⟩

def phA {r N : ℕ} (k : ℕ) (t : PointWithPlaces A n r N) : Equiv.Perm (Fin k → CuspOrPoint A n t.1.1) :=
  Equiv.piCongrRight fun _ => frA A n t.1.1 t.1.2.1

end HR
end G
end PadicSections
