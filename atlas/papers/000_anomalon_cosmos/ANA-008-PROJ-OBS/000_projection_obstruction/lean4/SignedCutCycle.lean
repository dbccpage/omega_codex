import Std

/-!
The algebraic step of §6.6.1. The input is the edge list of a surviving
term split into simple cycles. The paper proves that the moment parity
permits this decomposition and supplies the analytic coefficient.
-/

namespace SignedCutCycle

def signProduct (signs : Nat → Int) (edges : List Nat) : Int :=
  edges.foldr (fun edge acc => signs edge * acc) 1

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
    signProduct s cycles.flatten = signProduct t cycles.flatten := by
  induction cycles with
  | nil => rfl
  | cons cycle tail ih =>
    change signProduct s (cycle ++ tail.flatten) = signProduct t (cycle ++ tail.flatten)
    rw [signProduct_append, signProduct_append, agree cycle (by simp)]
    rw [ih (fun c hc => agree c (List.mem_cons.mpr (Or.inr hc)))]

/-- Scope: `isCycle` is an arbitrary predicate, edges are natural-number
indices and signs are arbitrary integers. This is the bookkeeping step that
agreement on every listed piece of bounded length gives agreement of the
product over the concatenation. It does not formalize graphs, simple
cycles, shortest changed cycles, `s_e = ±1`, or any analytic statement. -/
theorem agreementBelowShortestChangedCycle (s t : Nat → Int)
    (isCycle : List Nat → Prop) (cycles : List (List Nat)) (order : Nat)
    (decomposition : ∀ cycle ∈ cycles, isCycle cycle ∧ cycle.length ≤ order)
    (agree : ∀ cycle, isCycle cycle → cycle.length ≤ order → signProduct s cycle = signProduct t cycle) :
    signProduct s cycles.flatten = signProduct t cycles.flatten := by
  apply sameProductOfAgreeingCycles
  intro cycle member
  obtain ⟨valid, short⟩ := decomposition cycle member
  exact agree cycle valid short

/-- Deleting one supplied repeated edge leaves the sign product unchanged when
that sign squares to 1. The edge and the remaining list are inputs. This does
not decide which cycles exist, and it does not force every sign to be ±1. -/
theorem signProduct_pair_cancels (signs : Nat → Int) (edge : Nat) (rest : List Nat)
    (square : signs edge * signs edge = 1) :
    signProduct signs (edge :: edge :: rest) = signProduct signs rest := by
  unfold signProduct
  change signs edge * (signs edge * signProduct signs rest) = signProduct signs rest
  rw [← Int.mul_assoc, square, Int.one_mul]

#print axioms signProduct_append
#print axioms sameProductOfAgreeingCycles
#print axioms agreementBelowShortestChangedCycle
#print axioms signProduct_pair_cancels

end SignedCutCycle
