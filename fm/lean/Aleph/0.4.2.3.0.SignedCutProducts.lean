/-!
# Sign products along a supplied list of edge lists

Source: `atlas/papers/003_projection_obstruction/010_projection_obstruction`,
§6.6.1 and `lean4/SignedCutCycle.lean` (claim V6926-SIGNED-CYCLE-ONSET).

`signProduct` multiplies the integer signs of a list of edge indices.
Agreement on every listed piece implies agreement on the concatenation.
`isCycle` is an arbitrary predicate on lists. Edges are natural-number indices
and signs are arbitrary integers.

This file does not formalize graphs, simple cycles, shortest changed cycles,
signs restricted to `±1`, or the sine coefficient of the alternating ring.

AuthorityEffect: None.

Terms: the sign maps, the predicate `isCycle`, and the supplied lists.
-/

namespace Aleph.SignedCutProducts

def signProduct (signs : Nat → Int) (edges : List Nat) : Int :=
  edges.foldr (fun edge acc => signs edge * acc) 1

def joinEdges : List (List Nat) → List Nat
  | [] => []
  | cycle :: tail => cycle ++ joinEdges tail

theorem signProduct_append (signs : Nat → Int) (left right : List Nat) :
    signProduct signs (left ++ right) = signProduct signs left * signProduct signs right := by
  induction left with
  | nil => simp [signProduct]
  | cons edge tail ih =>
    change signs edge * signProduct signs (tail ++ right) =
      (signs edge * signProduct signs tail) * signProduct signs right
    rw [ih, Int.mul_assoc]

theorem sameProductOfAgreeingCycles (s t : Nat → Int) (cycles : List (List Nat))
    (agree : ∀ cycle ∈ cycles, signProduct s cycle = signProduct t cycle) :
    signProduct s (joinEdges cycles) = signProduct t (joinEdges cycles) := by
  induction cycles with
  | nil => rfl
  | cons cycle tail ih =>
    change signProduct s (cycle ++ joinEdges tail) = signProduct t (cycle ++ joinEdges tail)
    rw [signProduct_append, signProduct_append, agree cycle (by simp)]
    exact congrArg (fun z => signProduct t cycle * z)
      (ih (fun c hc => agree c (List.mem_cons_of_mem cycle hc)))

/-- Agreement on every listed piece whose predicate holds and whose length is
at most `order` gives agreement of the product over the concatenation. -/
theorem agreementBelowShortestChangedCycle (s t : Nat → Int)
    (isCycle : List Nat → Prop) (cycles : List (List Nat)) (order : Nat)
    (decomposition : ∀ cycle ∈ cycles, isCycle cycle ∧ cycle.length ≤ order)
    (agree : ∀ cycle, isCycle cycle → cycle.length ≤ order →
      signProduct s cycle = signProduct t cycle) :
    signProduct s (joinEdges cycles) = signProduct t (joinEdges cycles) := by
  apply sameProductOfAgreeingCycles
  intro cycle member
  obtain ⟨valid, short⟩ := decomposition cycle member
  exact agree cycle valid short

#print axioms signProduct_append
#print axioms sameProductOfAgreeingCycles
#print axioms agreementBelowShortestChangedCycle

end Aleph.SignedCutProducts
