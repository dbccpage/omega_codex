import Computation.KleeneArithmetic

/-!
# Finite evidence for partial Kleene evaluation

The program and input use the existing eight-constructor code and its
square-shell pairing. The evidence records the branching of a proposed
derivation. Every intermediate value is computed from its subtrace.
Search advances only after a verified positive result at the current index.
-/

namespace Aleph.KleeneCertificate

open OmegaCodex.Computation.KleeneDeciders OmegaCodex.Computation.KleeneArithmetic

inductive Trace where
  | leaf
  | unary (body : Trace)
  | binary (left right : Trace)
  deriving Repr

/-- Replay a finite trace against this particular program and input. -/
def replay : Trace → Code → Nat → Option Nat
  | .leaf, .zero, _ => some 0
  | .leaf, .succ, x => some (x + 1)
  | .leaf, .left, x => some (unpair x).1
  | .leaf, .right, x => some (unpair x).2
  | .unary t, .prec base _, x =>
    let (parameter, index) := unpair x
    if index = 0 then replay t base parameter else none
  | .unary t, .search body, x =>
    if replay t body x = some 0 then some (unpair x).2 else none
  | .binary l r, .pair first second, x => do
    let a ← replay l first x
    let b ← replay r second x
    return pair a b
  | .binary l r, .comp outer inner, x => do
    let midway ← replay l inner x
    replay r outer midway
  | .binary l r, .prec base step, x => do
    let (parameter, index + 1) := unpair x | none
    let previous ← replay l (.prec base step) (pair parameter index)
    replay r step (pair parameter (pair index previous))
  | .binary l r, .search body, x => do
    let some (_ + 1) := replay l body x | none
    let (parameter, index) := unpair x
    replay r (.search body) (pair parameter (index + 1))
  | _, _, _ => none

/-- Successful replay constructs a derivation of the actual output in the
original partial evaluation graph. -/
theorem replay_sound (trace : Trace) {code : Code} {input output : Nat}
    (h : replay trace code input = some output) : Eval code input output := by
  induction trace generalizing code input output with
  | leaf =>
    cases code <;> simp [replay] at h
    case zero => exact h ▸ Eval.zero _
    case succ => exact h ▸ Eval.succ _
    case left =>
      rw [← h]
      simpa [pair_unpair] using Eval.left (unpair input).1 (unpair input).2
    case right =>
      rw [← h]
      simpa [pair_unpair] using Eval.right (unpair input).1 (unpair input).2
  | unary t ih =>
    obtain ⟨parameter, index, rfl⟩ : ∃ a b, input = pair a b :=
      ⟨_, _, (pair_unpair input).symm⟩
    cases code <;> simp [replay, unpair_pair] at h
    case prec a b =>
      by_cases zero : index = 0
      · subst index
        exact .base (ih (by simpa using h))
      · simp [zero] at h
    case search a =>
      by_cases hit : replay t a (pair parameter index) = some 0
      · have eq : index = output := by simpa [hit] using h
        exact eq ▸ Eval.found (ih hit)
      · simp [hit] at h
  | binary l r leftIH rightIH =>
    cases code <;> simp only [replay] at h
    case zero | succ | left | right => cases h
    case pair a b =>
      obtain ⟨v,hv,rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w,hw,last⟩ := Option.bind_eq_some_iff.mp rest
      exact Option.some.inj last ▸ Eval.pair (leftIH hv) (rightIH hw)
    case comp a b =>
      obtain ⟨v,hv,rest⟩ := Option.bind_eq_some_iff.mp h
      exact .comp (leftIH hv) (rightIH rest)
    case prec a b =>
      obtain ⟨parameter, index, rfl⟩ : ∃ x n, input = pair x n :=
        ⟨_, _, (pair_unpair input).symm⟩
      cases index with
      | zero => simp [unpair_pair] at h
      | succ n =>
        simp only [unpair_pair] at h
        obtain ⟨old,earlier,next⟩ := Option.bind_eq_some_iff.mp h
        exact .stepRec (leftIH earlier) (rightIH next)
    case search a =>
      obtain ⟨parameter, index, rfl⟩ : ∃ x n, input = pair x n :=
        ⟨_, _, (pair_unpair input).symm⟩
      cases initial : replay l a (pair parameter index) with
      | none => simp [initial] at h
      | some v =>
        cases v with
        | zero => simp [initial] at h
        | succ v => exact .skip (leftIH initial) (rightIH (by simpa [initial, unpair_pair] using h))

/-- Every finite derivation in the original graph supplies just such a checked
trace, including primitive recursion and every candidate skipped by search. -/
theorem replay_complete {code : Code} {input output : Nat} (h : Eval code input output) :
    ∃ trace, replay trace code input = some output := by
  induction h with
  | zero x => exact ⟨.leaf, rfl⟩
  | succ x => exact ⟨.leaf, rfl⟩
  | left x y => exact ⟨.leaf, by simp [replay, unpair_pair]⟩
  | right x y => exact ⟨.leaf, by simp [replay, unpair_pair]⟩
  | pair _ _ ih1 ih2 | comp _ _ ih1 ih2 | stepRec _ _ ih1 ih2 | skip _ _ ih1 ih2 =>
    obtain ⟨l,hl⟩ := ih1
    obtain ⟨r,hr⟩ := ih2
    exact ⟨.binary l r, by simp [replay, unpair_pair, hl, hr]⟩
  | base _ ih | found _ ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨.unary t, by simp [replay, unpair_pair, ht]⟩

theorem accepted_iff (code : Code) (input output : Nat) :
    (∃ trace, replay trace code input = some output) ↔ Eval code input output :=
  ⟨fun ⟨t,h⟩ => replay_sound t h, replay_complete⟩

/-- The search terminates only on a zero at or after its supplied lower bound.
Positive successors can never supply such a last candidate. -/
theorem search_successor_refuses (trace : Trace) (parameter lower : Nat) :
    replay trace (.search .succ) (pair parameter lower) = none := by
  cases h : replay trace (.search .succ) (pair parameter lower) with
  | none => rfl
  | some k =>
    have finalZero := ((search_iff _ _ _ _).mp (replay_sound trace h)).2.1
    cases finalZero

/-- A zero at the supplied lower bound succeeds immediately. A fabricated
skip with that same body is rejected. -/
theorem search_trace_boundary (parameter lower : Nat) :
    replay (.unary .leaf) (.search .zero) (pair parameter lower) = some lower ∧
      replay (.binary .leaf (.unary .leaf)) (.search .zero) (pair parameter lower) = none := by
  simp [replay, unpair_pair]

/-- At parameter zero this body returns one at index zero, then zero at index
one. Omitting either the positive evaluation or the recursive base proof
prevents acceptance of that search. -/
theorem first_zero_after_positive :
    let body := Code.prec .succ .zero
    let first := Trace.unary .leaf
    let second := Trace.binary first .leaf
    replay (.binary first (.unary second)) (.search body) (pair 0 0) = some 1 ∧
      replay (.unary first) (.search body) (pair 0 0) = none ∧
      replay (.binary first (.unary .leaf)) (.search body) (pair 0 0) = none := by decide

#print axioms replay_sound
#print axioms replay_complete
#print axioms accepted_iff
#print axioms search_successor_refuses
#print axioms search_trace_boundary
#print axioms first_zero_after_positive

end Aleph.KleeneCertificate
