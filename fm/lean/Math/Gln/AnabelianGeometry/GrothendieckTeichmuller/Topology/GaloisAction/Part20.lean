import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Part03

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Topology

section
variable {I : Type}

open Classical in
def NormalFormCoordPoly (i0 k0 : I) (i : I) : MvPolynomial {i : I // i ≠ i0 ∧ i ≠ k0} ℂ :=
  if h : i ≠ i0 ∧ i ≠ k0 then MvPolynomial.X ⟨i, h⟩ else if i = i0 then 0 else 1

def NormalFormDifferencePoly (i0 k0 : I) (p : {p : I × I // p.1 ≠ p.2}) :
    MvPolynomial {i : I // i ≠ i0 ∧ i ≠ k0} ℂ :=
  NormalFormCoordPoly i0 k0 p.1.1 - NormalFormCoordPoly i0 k0 p.1.2

def NormalFormFreeCoord (i0 k0 : I) (ν : C(M I, PlaneConfiguration I)) (j : {i : I // i ≠ i0 ∧ i ≠ k0}) : C(M I, ℂ) :=
  ⟨fun x => (ν x).1 j.1, (continuous_apply j.1).comp (continuous_subtype_val.comp ν.continuous)⟩

theorem eval_normalFormCoordPoly (i0 k0 : I) (ν : C(M I, PlaneConfiguration I))
    (hν : ∀ a, mk (ν a) = a ∧ (ν a).1 i0 = 0 ∧ (ν a).1 k0 = 1) (x : M I) (i : I) :
    MvPolynomial.eval (fun j => NormalFormFreeCoord i0 k0 ν j x) (NormalFormCoordPoly i0 k0 i) = (ν x).1 i := by
  unfold NormalFormCoordPoly
  split_ifs with h1 h2
  · simp [NormalFormFreeCoord]
  · subst h2; simp [(hν x).2.1]
  · have : i = k0 := by
      by_contra h3; exact h1 ⟨h2, h3⟩
    subst this; simp [(hν x).2.2]

theorem normalForm_difference_ratio (i0 k0 : I) (ν : C(M I, PlaneConfiguration I))
    (hν : ∀ a, mk (ν a) = a ∧ (ν a).1 i0 = 0 ∧ (ν a).1 k0 = 1) (a : PlaneConfiguration I) (i j k l : I) :
    ((ν (mk a)).1 i - (ν (mk a)).1 j) * (a.1 k - a.1 l) =
      (a.1 i - a.1 j) * ((ν (mk a)).1 k - (ν (mk a)).1 l) := by
  have h : (Quotient.mk (affineSetoid I) (ν (mk a)) : M I) = Quotient.mk (affineSetoid I) a := (hν (mk a)).1
  obtain ⟨c, d, _, e⟩ := Quotient.exact h
  rw [e i, e j, e k, e l]; ring

end
end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
