import Aleph.«0.2.2.0.0.ObserverResolution»

/-!
# Finite report normal forms

AuthorityEffect: None.

Canonical class-label normal forms for a finite presentation on a supplied
enumeration `D : List Nat`, complete up to kernel equivalence on `D`.
-/

set_option autoImplicit false

namespace Aleph.FiniteReport

open Reasoning.ObserverResolution

/-- A report's equivalence relation restricted to the supplied enumeration. -/
def SameKernelOn (D : List Nat) (p q : Presentation) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, (p x = p y ↔ q x = q y)

/-- One class index per occurrence in `D`. The existing fiber index orders
classes by their last occurrence in this enumeration. -/
def canonicalLabels (D : List Nat) (p : Presentation) : List Nat :=
  D.map (fiberIdx D p)

theorem canonicalLabels_kernel (D : List Nat) (p : Presentation) (i j : Fin D.length) :
    (canonicalLabels D p)[i.val]? = (canonicalLabels D p)[j.val]? ↔ p D[i] = p D[j] := by
  simpa [canonicalLabels, List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt]
    using fiberIdx_eq_iff D p (List.getElem_mem i.isLt) (List.getElem_mem j.isLt)

/-- Numerical relabeling can depend on the supplied domain. Only preservation
of equality in both directions on that domain is required. -/
theorem canonicalLabels_eq_iff (D : List Nat) (p q : Presentation) :
    canonicalLabels D p = canonicalLabels D q ↔ SameKernelOn D p q := by
  rw [canonicalLabels, canonicalLabels, List.map_inj_left]
  constructor
  · intro same x hx y hy
    rw [← fiberIdx_eq_iff D p hx hy, ← fiberIdx_eq_iff D q hx hy, same x hx, same y hy]
  · exact fiberIdx_congr D p q

/-- Re-embed the labels on their original source identifiers using `fiberIdx`.
Running normalization again on the same enumeration gives the same word. -/
theorem canonicalLabels_idempotent (D : List Nat) (p : Presentation) :
    canonicalLabels D (fiberIdx D p) = canonicalLabels D p :=
  (canonicalLabels_eq_iff D _ _).mpr (fun _ hx _ hy => fiberIdx_eq_iff D p hx hy)

/-- Normalizing the representative of a family of questions preserves the
joint agreement of all the questions on every listed pair. -/
theorem question_labels_kernel (D : List Nat) (questions : List (Nat → Nat))
    (i j : Fin D.length) :
    (canonicalLabels D (pQ D questions))[i.val]? =
        (canonicalLabels D (pQ D questions))[j.val]? ↔ SigEq questions D[i] D[j] :=
  (canonicalLabels_kernel D _ i j).trans
    (pQ_exact D questions _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt))

/-- An observer missing a distinction can agree with two presentations that
normalize to different words, even with the source enumeration fixed. -/
theorem observer_does_not_fix_labels (D : List Nat) (E : Evaluator) {x y : Nat}
    (hx : x ∈ D) (hy : y ∈ D) (distinct : x ≠ y) (missed : verdictB E x y = false) :
    ∃ p q : Presentation, Consistent D E p ∧ Consistent D E q ∧
      canonicalLabels D p ≠ canonicalLabels D q := by
  obtain ⟨p, q, hp, hq, same, separated⟩ :=
    observer_cannot_read_resolution D E hx hy distinct missed
  exact ⟨p, q, hp, hq, fun eq => separated (((canonicalLabels_eq_iff D p q).mp eq x hx y hy).mp same)⟩

#print axioms canonicalLabels_kernel
#print axioms canonicalLabels_eq_iff
#print axioms canonicalLabels_idempotent
#print axioms question_labels_kernel
#print axioms observer_does_not_fix_labels

end Aleph.FiniteReport
