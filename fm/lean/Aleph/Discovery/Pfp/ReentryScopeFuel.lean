import Aleph.Discovery.Pfp.ProposalFidelityCore

/-!
# Recursive re-entry, evidence scope, shared fuel (Discovery/Pfp, piece 2)

Source: `atlas/papers/008_proposal_fidelity_protocol/pfp/
014_pfp_recursive_reentry_and_evidence_scope/paper.md` at
`cf80c893245e0de65906f4d519d406d766444569` (v0.2.0), with the
receipt-scope residue of Paper 013 §2.  AuthorityEffect: None.

Terms: task representations `P₀ … Pₙ` are supplied as a family of
solution carriers `Sol : Nat → Type`; backward maps `b i : Sol (i+1)
→ Sol i`, forward coverage maps `f i : Sol i → Sol (i+1)`, checked
predicates, certificate bindings (task/checker/parent identity),
and operation charges are supplied inputs.  This file proves only
the finite composition, recovery, shared-fuel, and countermodel
core.  It does not construct adapters, prove checker soundness,
validate a grant, model a scheduler/wall-clock/authority, or show
that recursion solves the original task.  Costs here are exact
`Nat` charges (a common scaling of the paper's rational `δ, B`);
the rational form is exercised in the Python controls.
-/

namespace Aleph.Discovery.Pfp

/-! ## 1. Backward decoding and forward coverage (014 §2)

Edge obligations are hypotheses, not consequences of the maps
existing: a backward map can exist while checkedness does not
transport along it (`decode_without_edge_obligation_unsound`). -/

/-- Decode a solution at level `n` back to level `0` by applying
    `b (n-1), …, b 0` in that order. -/
def decode {Sol : Nat → Type} (b : ∀ i, Sol (i + 1) → Sol i) :
    ∀ n, Sol n → Sol 0
  | 0, w => w
  | n + 1, w => decode b n (b n w)

/-- Forward coverage transport from level `0` to level `n`. -/
def encode {Sol : Nat → Type} (f : ∀ i, Sol i → Sol (i + 1)) :
    ∀ n, Sol 0 → Sol n
  | 0, w => w
  | n + 1, w => f n (encode f n w)

/-- Boundary check, empty history: decoding is the identity. -/
theorem decode_zero {Sol : Nat → Type} (b : ∀ i, Sol (i + 1) → Sol i)
    (w : Sol 0) : decode b 0 w = w := rfl

/-- Finite composition, backward direction: if every edge transports
    checkedness backward, a checked solution at `Pₙ` decodes to a
    checked solution at `P₀`.  Sufficiency only; the edge obligations
    are exactly the hypotheses that cannot be dropped (see the
    countermodel below). -/
theorem decode_checked {Sol : Nat → Type}
    (b : ∀ i, Sol (i + 1) → Sol i) (Checked : ∀ i, Sol i → Prop)
    (hedge : ∀ i w, Checked (i + 1) w → Checked i (b i w)) :
    ∀ n w, Checked n w → Checked 0 (decode b n w)
  | 0, _, h => h
  | n + 1, w, h => decode_checked b Checked hedge n (b n w) (hedge n w h)

/-- Finite composition, forward direction: if every edge transports
    the coverage predicate forward, coverage at `P₀` reaches `Pₙ`.
    Arrows reversed relative to `decode_checked`; neither direction
    implies the other without further hypotheses. -/
theorem encode_covered {Sol : Nat → Type}
    (f : ∀ i, Sol i → Sol (i + 1)) (Covered : ∀ i, Sol i → Prop)
    (hedge : ∀ i w, Covered i w → Covered (i + 1) (f i w)) :
    ∀ n w, Covered 0 w → Covered n (encode f n w)
  | 0, _, h => h
  | n + 1, w, h => hedge n (encode f n w) (encode_covered f Covered hedge n w h)

/-- Recovery law composes: if `b i ∘ f i = id` at every edge, then
    decoding an encoded original witness recovers it exactly.
    Witness identity is exactly what existence-preservation alone
    does not give (`existence_preserving_loses_witness`). -/
theorem decode_encode_recovery {Sol : Nat → Type}
    (b : ∀ i, Sol (i + 1) → Sol i) (f : ∀ i, Sol i → Sol (i + 1))
    (hrec : ∀ i w, b i (f i w) = w) :
    ∀ n w, decode b n (encode f n w) = w
  | 0, _ => rfl
  | n + 1, w => by
      show decode b n (b n (f n (encode f n w))) = w
      rw [hrec n (encode f n w)]
      exact decode_encode_recovery b f hrec n w

/-- Countermodel: a backward map existing does not transport
    checkedness.  The inner scope checks everything, the outer
    scope checks nothing, and decoding lands outside the outer
    checked set.  Scope-escape is blocked only by the edge
    obligation, not by the map's existence. -/
theorem decode_without_edge_obligation_unsound :
    ∃ (Sol : Nat → Type) (b : ∀ i, Sol (i + 1) → Sol i)
      (Checked : ∀ i, Sol i → Prop) (w : Sol 1),
      Checked 1 w ∧ ¬ Checked 0 (decode b 1 w) :=
  ⟨fun _ => Unit, fun _ _ => (), fun i _ => i = 1, (), rfl,
    fun h => Nat.noConfusion h⟩

/-! ## 2. Soundness is not coverage; existence is not identity (014 §3) -/

/-- The paper's vacuous-soundness example, typed: original solutions
    `{0}` (`Unit`), target solutions empty.  The empty backward map
    is sound (vacuously), yet no forward coverage map exists, so a
    target search can fail despite an original solution. -/
theorem soundness_not_coverage :
    (∀ w : Empty, (fun e : Empty => e.elim) w = ()) ∧
    ¬ ∃ _f : Unit → Empty, True := by
  constructor
  · intro w; cases w
  · rintro ⟨f, -⟩; exact (f ()).elim

/-- Existence preservation loses witness identity without the
    recovery law: `Bool → Unit → Bool` preserves existence in both
    directions but sends `false` to `true`. -/
theorem existence_preserving_loses_witness :
    ∃ (b : Unit → Bool) (f : Bool → Unit),
      (∀ w : Bool, b (f w) = true) ∧ b (f false) ≠ false :=
  ⟨fun _ => true, fun _ => (), fun _ => rfl, by decide⟩

/-! ## 3. Antibody transfer (014 §4)

A rejection predicate's validity is task-relative.  Unchanged
syntax does not transfer validity across a task change. -/

/-- Validity of rejection predicate `r` for solution predicate `S`:
    everything `r` rejects is a non-solution. -/
def RejectionValid {W : Type} (r : W → Bool) (S : W → Prop) : Prop :=
  ∀ w, r w = true → ¬ S w

/-- The paper's counterexample on `{0,1}` (`Bool`, `false = 0`,
    `true = 1`): rejecting `1` is valid for `Sol P = {0}` and
    destroys the only solution of the changed task `Sol P' = {1}`.
    Same predicate, opposite validity: transfer requires a checked
    target validity condition or a transport theorem. -/
theorem antibody_transfer_counterexample :
    RejectionValid (fun w : Bool => w) (fun w => w = false) ∧
    ¬ RejectionValid (fun w : Bool => w) (fun w => w = true) := by
  constructor
  · intro w hr hS; rw [hS] at hr; exact Bool.noConfusion hr
  · intro h
    exact h true rfl rfl

/-- Positive direction, stated exactly: validity for the target is
    what licenses rejection there.  If `r` is valid for `S'` and
    rejects `w`, then `w` is not an `S'`-solution.  This is the
    hypothesis the counterexample shows cannot be replaced by
    source validity. -/
theorem rejection_valid_target {W : Type} (r : W → Bool) (S' : W → Prop)
    (h : RejectionValid r S') (w : W) (hr : r w = true) : ¬ S' w :=
  h w hr

/-! ## 4. Shared fuel (014 §2, §5)

All prefixes charge one original budget.  The bound is on
operations executed, not on solving: exhaustion is a distinct
terminal outcome from success. -/

/-- Total charge of a history. -/
def totalCharge : List Nat → Nat
  | [] => 0
  | c :: cs => c + totalCharge cs

/-- If every operation costs at least `δ`, total charge is at least
    `length * δ`.  Exact `Nat` arithmetic throughout. -/
theorem length_mul_le_totalCharge (δ : Nat) :
    ∀ cs : List Nat, (∀ c ∈ cs, δ ≤ c) →
      cs.length * δ ≤ totalCharge cs
  | [], _ => by simp [totalCharge]
  | c :: cs, h => by
      have hc : δ ≤ c := h c (List.mem_cons_self)
      have ih := length_mul_le_totalCharge δ cs
        (fun x hx => h x (List.mem_cons_of_mem c hx))
      simp only [List.length_cons, totalCharge]
      calc (cs.length + 1) * δ = cs.length * δ + δ := by
            rw [Nat.add_mul, Nat.one_mul]
        _ ≤ totalCharge cs + c := Nat.add_le_add ih hc
        _ = c + totalCharge cs := Nat.add_comm _ _

/-- Shared-fuel bound: per-operation cost at least `δ > 0` and total
    charge at most the one original budget `B` bound the number of
    operations by `B / δ` (Nat division, i.e. `⌊B/δ⌋`).  This
    bounds execution; it does not establish that the original
    problem has been solved (`fuel_bound_not_solution`). -/
theorem operations_le_budget_div (δ B : Nat) (hδ : 0 < δ)
    (cs : List Nat) (hcost : ∀ c ∈ cs, δ ≤ c)
    (hbudget : totalCharge cs ≤ B) :
    cs.length ≤ B / δ := by
  rw [Nat.le_div_iff_mul_le hδ]
  exact Nat.le_trans (length_mul_le_totalCharge δ cs hcost) hbudget

/-- Degenerate case: `δ > 0` cannot be dropped.  Zero-cost
    operations against a zero budget execute unboundedly many
    steps while satisfying every other hypothesis. -/
theorem zero_delta_no_bound :
    totalCharge [0, 0, 0] ≤ 0 ∧ ¬ ([0, 0, 0].length ≤ 0 / 0) := by
  decide

/-- Degenerate case: budget below one operation's minimum cost
    admits no operation at all. -/
theorem budget_below_delta_no_ops (δ B : Nat) (h : B < δ)
    (cs : List Nat) (hcost : ∀ c ∈ cs, δ ≤ c)
    (hbudget : totalCharge cs ≤ B) : cs = [] := by
  cases cs with
  | nil => rfl
  | cons c cs =>
      exfalso
      have hc : δ ≤ c := hcost c (List.mem_cons_self)
      simp only [totalCharge] at hbudget
      have hδB : δ ≤ B :=
        Nat.le_trans hc (Nat.le_trans (Nat.le_add_right c _) hbudget)
      exact Nat.not_succ_le_self B (Nat.lt_of_lt_of_le h hδB)

/-- Fuel-laundering countermodel: a child that resets consumed fuel
    passes a per-segment budget check while the shared budget is
    exceeded.  Budget `B = 2`, unit costs, history `[1,1,1]`: the
    last segment alone charges `1 ≤ 2`, but the one original
    budget is charged `3 > 2`.  The reset is exactly the dropped
    hypothesis "all prefixes charge one original budget". -/
theorem fuel_reset_launders :
    totalCharge [1] ≤ 2 ∧ ¬ totalCharge [1, 1, 1] ≤ 2 ∧
    [1, 1, 1].length = 3 ∧ ¬ (3 ≤ 2 / 1) := by
  decide

/-- Prefix monotonicity: extending a history never refunds charge.
    Consumed fuel stays consumed under any continuation. -/
theorem totalCharge_append_le (cs ds : List Nat) :
    totalCharge cs ≤ totalCharge (cs ++ ds) := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
      simp only [List.cons_append, totalCharge]
      exact Nat.add_le_add_left ih c

/-- Exhaustion is not success: the fuel bound can hold with no
    target solution in existence at all (014 §3 instance).  A
    bounded history therefore certifies bounded execution only. -/
theorem fuel_bound_not_solution :
    [1, 1].length ≤ 2 / 1 ∧ ¬ ∃ _w : Empty, True := by
  constructor
  · decide
  · rintro ⟨w, -⟩; exact w.elim

/-! ## 5. Certificate binding: stale parent, changed task, fuel reset
(014 §1, §5; `code/replay.py` `check_step`)

A certificate binds task, checker version, parent receipt, budget
identity, consumed fuel, and charge.  The structure below is the
replay's exact nonnegative-integer, unit-profile contract typed:
`used`/`budget`/`charge` are `Nat`, so the replay's boolean-cost
and negative-fuel refusals are typing facts here, not checks.
Identity binding itself (hashes, host state) is a priced Term;
here identity is exact equality of declared identifiers. -/

/-- One re-entry certificate's declared bindings (014 replay shape). -/
structure Cert where
  taskId : Nat
  checkerId : Nat
  receiptId : Nat
  parentId : Nat
  used : Nat
  budget : Nat
  charge : Nat

/-- A child continues a parent iff every binding matches the replay
    contract: same task, same checker, parent receipt named, same
    budget (no budget reset), consumed fuel advances by exactly the
    positive charge (no fuel reset), and the shared budget is not
    exceeded. -/
def Continues (parent child : Cert) : Prop :=
  child.taskId = parent.taskId ∧ child.checkerId = parent.checkerId ∧
  child.parentId = parent.receiptId ∧ child.budget = parent.budget ∧
  child.used = parent.used + child.charge ∧ 0 < child.charge ∧
  child.used ≤ parent.budget

/-- Binding composition: continuation is transitive for task,
    checker, and budget identity along a chain, so the last
    certificate is bound to the original task/checker/budget. -/
theorem continues_trans {a b c : Cert} (hab : Continues a b)
    (hbc : Continues b c) :
    c.taskId = a.taskId ∧ c.checkerId = a.checkerId ∧
    c.budget = a.budget :=
  ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1, hbc.2.2.2.1.trans hab.2.2.2.1⟩

/-- Consumed fuel strictly increases along a continuation step:
    re-entry cannot refund or reset fuel. -/
theorem continues_used_lt {a b : Cert} (h : Continues a b) :
    a.used < b.used := by
  rw [h.2.2.2.2.1]
  exact Nat.lt_add_of_pos_right h.2.2.2.2.2.1

/-- A continuing child is within the one shared budget. -/
theorem continues_within_budget {a b : Cert} (h : Continues a b) :
    b.used ≤ b.budget := by
  rw [h.2.2.2.1]; exact h.2.2.2.2.2.2

/-- Positive detection, replay instance: the two charged unit steps
    of 014 §5 continue; each named refusal fires.  Parent
    `(task 0, checker 0, receipt 0, used 0, budget 2)`, children
    charging 1 each. -/
theorem replay_two_steps_continue :
    Continues ⟨0, 0, 0, 0, 0, 2, 0⟩ ⟨0, 0, 1, 0, 1, 2, 1⟩ ∧
    Continues ⟨0, 0, 1, 0, 1, 2, 1⟩ ⟨0, 0, 2, 1, 2, 2, 1⟩ :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, Nat.one_pos, by decide⟩,
   ⟨rfl, rfl, rfl, rfl, rfl, Nat.one_pos, by decide⟩⟩

/-- Positive detection: stale parent (names receipt 0 instead of 1). -/
theorem stale_parent_rejected :
    ¬ Continues ⟨0, 0, 1, 0, 1, 2, 1⟩ ⟨0, 0, 2, 0, 2, 2, 1⟩ := by
  intro h; cases h.2.2.1

/-- Positive detection: changed task.  A changed assumption set is a
    changed or conditional task result, not a continuation. -/
theorem changed_task_rejected :
    ¬ Continues ⟨0, 0, 1, 0, 1, 2, 1⟩ ⟨1, 0, 2, 1, 2, 2, 1⟩ := by
  intro h; cases h.1

/-- Positive detection: changed checker version. -/
theorem changed_checker_rejected :
    ¬ Continues ⟨0, 0, 1, 0, 1, 2, 1⟩ ⟨0, 1, 2, 1, 2, 2, 1⟩ := by
  intro h; cases h.2.1

/-- Positive detection: fuel reset (child claims `used = 0`). -/
theorem fuel_reset_rejected :
    ¬ Continues ⟨0, 0, 1, 0, 1, 2, 1⟩ ⟨0, 0, 2, 1, 0, 2, 1⟩ := by
  intro h; cases h.2.2.2.2.1

/-- Positive detection: budget reset (child claims budget 200). -/
theorem budget_reset_rejected :
    ¬ Continues ⟨0, 0, 1, 0, 1, 2, 1⟩ ⟨0, 0, 2, 1, 2, 200, 1⟩ := by
  intro h; cases h.2.2.2.1

/-- Positive detection: zero charge is not a continuation step;
    free re-entry would defeat the fuel bound (`zero_delta_no_bound`). -/
theorem zero_charge_rejected :
    ¬ Continues ⟨0, 0, 1, 0, 1, 2, 1⟩ ⟨0, 0, 2, 1, 1, 2, 0⟩ := by
  intro h; exact Nat.not_succ_le_zero 0 h.2.2.2.2.2.1

/-- Continuation does not determine budget compliance of a further
    step, and carries no authorization: binding, checkedness, fuel,
    and authorization are separate obligations (authorization:
    piece 1, `receipt_does_not_construct_authorization`).  Two
    children continue the same parent; only one's charge fits a
    remaining budget of 1. -/
theorem continuation_not_budget_compliance :
    ∃ c₁ c₂ : Cert, Continues ⟨0, 0, 0, 0, 0, 2, 0⟩ c₁ ∧
      Continues ⟨0, 0, 0, 0, 0, 2, 0⟩ c₂ ∧
      c₁.charge ≤ 1 ∧ ¬ c₂.charge ≤ 1 :=
  ⟨⟨0, 0, 1, 0, 1, 2, 1⟩, ⟨0, 0, 1, 0, 2, 2, 2⟩,
   ⟨rfl, rfl, rfl, rfl, rfl, Nat.one_pos, by decide⟩,
   ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩,
   Nat.le_refl 1, by decide⟩

/-! ## Axioms audit -/

#print axioms decode_zero
#print axioms decode_checked
#print axioms encode_covered
#print axioms decode_encode_recovery
#print axioms decode_without_edge_obligation_unsound
#print axioms soundness_not_coverage
#print axioms existence_preserving_loses_witness
#print axioms antibody_transfer_counterexample
#print axioms rejection_valid_target
#print axioms length_mul_le_totalCharge
#print axioms operations_le_budget_div
#print axioms zero_delta_no_bound
#print axioms budget_below_delta_no_ops
#print axioms fuel_reset_launders
#print axioms totalCharge_append_le
#print axioms fuel_bound_not_solution
#print axioms continues_trans
#print axioms continues_used_lt
#print axioms continues_within_budget
#print axioms replay_two_steps_continue
#print axioms stale_parent_rejected
#print axioms changed_task_rejected
#print axioms changed_checker_rejected
#print axioms fuel_reset_rejected
#print axioms budget_reset_rejected
#print axioms zero_charge_rejected
#print axioms continuation_not_budget_compliance

end Aleph.Discovery.Pfp
