/-
  Aleph/Foundation/PortGluing.lean
  Ledger IDs: M01 (local records do not determine incidence),
  M02 (binary port gluing represents finite chains),
  M03 (orientation obstruction separating traversal `L+` from comparison `L-`).
  Core Lean 4 only (`import Init`). Zero `sorry`, zero `admit`, zero custom axioms.
-/

import Init

namespace Aleph.Foundation

/-- Ordered two-port record. -/
structure Rec (P Q : Type) where
  p : P
  q : Q
deriving DecidableEq

/-- A local port tagged with its input/output role. -/
inductive Port (P Q : Type) where
  | pin (x : P) : Port P Q
  | pout (x : Q) : Port P Q
deriving DecidableEq

/-- A witnessed binary gluing edge between two ports. -/
abbrev Glue (P Q : Type) := Port P Q × Port P Q

/-- Finite presentation: local records plus explicit binary port gluings. -/
structure Pres (P Q : Type) where
  recs : List (Rec P Q)
  glue : List (Glue P Q)

/-- Local record view (forgetting all cross-record gluings). -/
def localView {P Q : Type} (t : Pres P Q) : List (Rec P Q) := t.recs

/-- A witnessed composite step connects `r.q` to `s.p`. -/
def hasTrace {P Q : Type} (t : Pres P Q) (r s : Rec P Q) : Prop :=
  (Port.pout r.q, Port.pin s.p) ∈ t.glue

/-- M01: Identical local record multisets can differ on witnessed composition. -/
theorem local_records_do_not_determine_incidence :
    ∃ t₁ t₂ : Pres Bool Bool,
      localView t₁ = localView t₂ ∧
      (¬ ∃ r s : Rec Bool Bool, hasTrace t₁ r s) ∧
      (∃ r s : Rec Bool Bool, hasTrace t₂ r s) := by
  refine ⟨⟨[⟨true, false⟩, ⟨false, true⟩], []⟩,
          ⟨[⟨true, false⟩, ⟨false, true⟩], [(Port.pout false, Port.pin false)]⟩,
          rfl, ?_, ?_⟩
  · rintro ⟨_, _, h⟩
    cases h
  · exact ⟨⟨true, false⟩, ⟨false, true⟩, List.Mem.head _⟩

/-- Chain gluing connecting consecutive records in a finite list. -/
def chainGlue {P Q : Type} : List (Rec P Q) → List (Glue P Q)
  | [] => []
  | [_] => []
  | r :: s :: rs => (Port.pout r.q, Port.pin s.p) :: chainGlue (s :: rs)

/-- M02: Explicit binary port gluing suffices to witness every consecutive step in a chain. -/
theorem gluing_represents_finite_chain {P Q : Type}
    (r s : Rec P Q) (rest : List (Rec P Q)) :
    hasTrace ⟨r :: s :: rest, chainGlue (r :: s :: rest)⟩ r s :=
  List.Mem.head _

/-- Bijection structure (zero-Mathlib alternative to `Equiv.Perm`). -/
structure Bijection (α : Type) where
  toFun : α → α
  invFun : α → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

/-- Minimal two-record port space: `(recordIdx, role)` where `true = p`, `false = q`. -/
abbrev Port2 := Bool × Bool

/-- Coherent traversal 2-loop `L+`: opposite roles across distinct records. -/
def Lplus (x y : Port2) : Prop := x.2 ≠ y.2 ∧ x.1 ≠ y.1

/-- Comparison 2-loop `L-`: identical roles across distinct records. -/
def Lminus (x y : Port2) : Prop := x.2 = y.2 ∧ x.1 ≠ y.1

/-- M03: No role-preserving bijection maps `L-` to `L+`. -/
theorem orientation_forget_obstruction :
    ¬ ∃ e : Bijection Port2,
        (∀ x : Port2, (e.toFun x).2 = x.2) ∧
        (∀ x y : Port2, Lminus x y ↔ Lplus (e.toFun x) (e.toFun y)) := by
  rintro ⟨e, hpol, hiso⟩
  have h : Lminus (false, true) (true, true) := ⟨rfl, by decide⟩
  have h' : Lplus (e.toFun (false, true)) (e.toFun (true, true)) := (hiso _ _).mp h
  have heq : (e.toFun (false, true)).2 = (e.toFun (true, true)).2 := by
    rw [hpol, hpol]
  exact h'.1 heq

/-- M03 (Forgetting orientation): after dropping port roles, `L+` and `L-` coincide. -/
theorem forget_orientation_equal (i j : Bool) :
    (∃ a b : Bool, Lplus (i, a) (j, b)) ↔ (∃ a b : Bool, Lminus (i, a) (j, b)) := by
  constructor
  · rintro ⟨a, _, _, hij⟩
    exact ⟨a, a, rfl, hij⟩
  · rintro ⟨_, _, _, hij⟩
    exact ⟨true, false, fun h => Bool.noConfusion h, hij⟩

end Aleph.Foundation
