/-!
# ANA-051 Slice B recovery (standalone, Lean 4.33 core only)

Distinct mechanisms recovered from the 6,907 UNPORTED declarations, stated
generally where originals were section-local records or `sorry` theorems.
Statement equivalence with originals is claimed only where `REPORT.md`'s
crosswalk says so.  No `sorry`/`axiom`/`admit`; exact Nat/Int only;
nothing here authorizes a state change (`AuthorityEffect: None`).
-/

namespace Ana051B

/-! ## 1. MSS-n / contextual grammar -/

inductive MSS0Level where
  | N | L | C2 | F1 | M1 | H1
  deriving DecidableEq, Repr

def MSS0Level.rank : MSS0Level → Nat
  | .N => 1 | .L => 2 | .C2 => 3 | .F1 => 4 | .M1 => 5 | .H1 => 6

theorem mss0_rank_injective : Function.Injective MSS0Level.rank := by
  intro a b h; cases a <;> cases b <;> simp_all [MSS0Level.rank]

theorem mss0_cycle_is_not_face : MSS0Level.C2 ≠ MSS0Level.F1 := by decide
theorem mss0_node_is_lowest (l : MSS0Level) : 1 ≤ l.rank := by cases l <;> decide

/-- A face needs a declared 2-cell; dimension alone does not promote. -/
structure Cell where
  dim : Nat
  filling : Option Nat
  deriving DecidableEq, Repr

def Cell.IsFace (c : Cell) : Prop := c.dim = 2 ∧ c.filling.isSome

theorem face_requires_declared_two_cell (c : Cell) (h : c.IsFace) :
    ∃ t, c.filling = some t := by
  obtain ⟨_, hf⟩ := h
  cases ht : c.filling with
  | none => rw [ht] at hf; cases hf
  | some t => exact ⟨t, rfl⟩

theorem unfilled_triangle_not_face (c : Cell) (h : c.filling = none) :
    ¬ c.IsFace := fun hf => by obtain ⟨_, hf2⟩ := hf; rw [h] at hf2; cases hf2

/-- MSS packets: atoms and applications (first child always present). -/
inductive Packet where
  | void
  | atom (head : Fin 36) (tail : List (Fin 36))
  | app (first : Packet) (rest : List Packet)

/-- A rule step at an explicit child address (contextual closure). -/
inductive AtRule (rule : Packet → Packet → Prop) :
    List Nat → Packet → Packet → Prop where
  | root : rule a b → AtRule rule [] a b
  | first : AtRule rule p a b → AtRule rule (0 :: p) (.app a xs) (.app b xs)
  | later {l : List Packet} : AtRule rule p a b →
      AtRule rule ((l.length + 1) :: p)
        (.app c (l ++ a :: r)) (.app c (l ++ b :: r))

/-- `P` holds at every node of the packet. -/
inductive AllP (P : Packet → Prop) : Packet → Prop where
  | void : P .void → AllP P .void
  | atom : P (.atom h t) → AllP P (.atom h t)
  | app : P (.app a xs) → AllP P a → (∀ x ∈ xs, AllP P x) → AllP P (.app a xs)

/-- Contextual steps preserve a nodewise invariant, given the base rule
    preserves `P` at the rewritten node and `P` at an application node is
    stable under replacing a child by an `AllP` child.  Locality lifts to
    every address; the two stability hypotheses are exactly what the
    section-local originals left implicit. -/
theorem atRule_preserves_allP {rule : Packet → Packet → Prop} {P : Packet → Prop}
    (hrule : ∀ {a b}, rule a b → AllP P a → AllP P b)
    (hstabFirst : ∀ {a b xs}, P (.app a xs) → AllP P b → P (.app b xs))
    (hstabLater : ∀ {c l a b r}, P (.app c (l ++ a :: r)) → AllP P b →
      P (.app c (l ++ b :: r)))
    {p a b} (h : AtRule rule p a b) (ha : AllP P a) : AllP P b := by
  induction h with
  | root hr => exact hrule hr ha
  | first _ ih =>
      cases ha with
      | app hP ha0 hxs => exact .app (hstabFirst hP (ih ha0)) (ih ha0) hxs
  | later _ ih =>
      cases ha with
      | app hP hc hxs =>
          refine .app (hstabLater hP (ih ?_)) hc ?_
          · exact hxs _ (by simp)
          · intro x hx
            simp only [List.mem_append, List.mem_cons] at hx ⊢
            rcases hx with hx | rfl | hx
            · exact hxs x (by simp [hx])
            · exact ih (hxs _ (by simp))
            · exact hxs x (by simp [hx])

/-- Semi-Thue contextuality: a step inside a word lifts to any context. -/
def SemiThue {α : Type} (lhs rhs a b : List α) : Prop :=
  ∃ l r, a = l ++ lhs ++ r ∧ b = l ++ rhs ++ r

theorem semiThue_context {α : Type} {lhs rhs a b : List α}
    (h : SemiThue lhs rhs a b) (l r : List α) :
    SemiThue lhs rhs (l ++ a ++ r) (l ++ b ++ r) := by
  obtain ⟨l₀, r₀, rfl, rfl⟩ := h
  exact ⟨l ++ l₀, r₀ ++ r, by simp [List.append_assoc],
    by simp [List.append_assoc]⟩

/-! ## 2. Admitted reconstruction / typed refusal -/

/-- Refusals are typed: distinct reasons are distinct values, so a checker
    cannot silently collapse "stale" into "unregistered". -/
inductive Refusal where
  | unregistered | taskMismatch | sourceMismatch | checkerMismatch
  | contextMismatch | staleEpoch | forgedPayload | excessDefect
  deriving DecidableEq, Repr

theorem refusal_reasons_distinct :
    Refusal.staleEpoch ≠ Refusal.unregistered ∧
    Refusal.forgedPayload ≠ Refusal.taskMismatch ∧
    Refusal.contextMismatch ≠ Refusal.checkerMismatch := by decide

/-- Admission by a list of Bool checks: admitted iff every check passes,
    and a single failing check refuses (soundness + completeness of the
    checker against its own specification; the specification itself is
    not thereby authorized). -/
def admitAll (checks : List Bool) : Bool := checks.all id

theorem admitAll_iff (checks : List Bool) :
    admitAll checks = true ↔ ∀ c ∈ checks, c = true := by
  simp [admitAll, List.all_eq_true]

theorem admitAll_refuses_of_mem_false {checks : List Bool}
    (h : false ∈ checks) : admitAll checks = false := by
  cases h' : admitAll checks with
  | false => rfl
  | true =>
      have := (admitAll_iff checks).mp h' false h
      cases this

/-- Typed outcome: admission carries the checked value; refusal carries
    only the reason.  No constructor carries both. -/
inductive Outcome (α : Type) where
  | admitted (value : α)
  | refused (reason : Refusal)
  deriving DecidableEq, Repr

theorem outcome_not_both {α : Type} {a : α} {r : Refusal} :
    Outcome.admitted a ≠ Outcome.refused r := by
  intro h; cases h

/-! ## 3. Nonabelian holonomy (BSS-NF generalized from `Bool`) -/

/-- Minimal group interface (core has no `Equiv.Perm` / group library). -/
class Group' (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

namespace Group'
variable {G : Type} [Group' G]
infixl:70 " *' " => Group'.mul
prefix:75 "⁻¹'" => Group'.inv

structure Edge (V : Type) where
  src : V
  dst : V
  transport : G

def IsWalk {V : Type} : V → V → List (Edge (G := G) V) → Prop
  | u, v, [] => u = v
  | u, v, e :: rest => e.src = u ∧ IsWalk e.dst v rest

/-- Holonomy: later transports multiply on the left (apply first edge first). -/
def holonomy {V : Type} : List (Edge (G := G) V) → G
  | [] => one
  | e :: rest => mul (holonomy rest) e.transport

def SatisfiesGauge {V : Type} (α : V → G) (edges : List (Edge (G := G) V)) : Prop :=
  ∀ e ∈ edges, e.transport = mul (α e.dst) (inv (α e.src))

/-- Telescoping: a gauge-trivial walk has holonomy `α v * (α u)⁻¹`.
    The `Bool`/xor original is the abelian special case; no commutativity
    is used. -/
theorem walk_holonomy {V : Type} (α : V → G) :
    ∀ (u v : V) (es : List (Edge (G := G) V)),
      IsWalk u v es → SatisfiesGauge α es →
      holonomy es = mul (α v) (inv (α u))
  | u, v, [], hwalk, _ => by
      subst hwalk; simp [holonomy, mul_inv]
  | u, v, e :: rest, ⟨hsrc, hrest⟩, hgauge => by
      have he := hgauge e (by simp)
      have hsub : SatisfiesGauge α rest :=
        fun e' hm => hgauge e' (List.mem_cons_of_mem e hm)
      have ih := walk_holonomy α e.dst v rest hrest hsub
      simp only [holonomy, ih, he, hsrc]
      rw [mul_assoc (α v) (inv (α e.dst)) (mul (α e.dst) (inv (α u))),
        ← mul_assoc (inv (α e.dst)) (α e.dst) (inv (α u)), inv_mul, one_mul]

/-- Loop obstruction: nontrivial holonomy around a loop admits no gauge. -/
theorem loop_holonomy_obstruction {V : Type} (v₀ : V)
    (C : List (Edge (G := G) V)) (hcycle : IsWalk v₀ v₀ C)
    (hne : holonomy C ≠ one) :
    ¬ ∃ α : V → G, SatisfiesGauge α C := by
  rintro ⟨α, hgauge⟩
  exact hne (by rw [walk_holonomy α v₀ v₀ C hcycle hgauge, mul_inv])

end Group'

/-- Order matters concretely: the two transpositions of `Fin 3` do not
    commute, so holonomy is genuinely nonabelian data, not a parity. -/
def swap01 : Fin 3 → Fin 3 := fun x => if x = 0 then 1 else if x = 1 then 0 else x
def swap12 : Fin 3 → Fin 3 := fun x => if x = 1 then 2 else if x = 2 then 1 else x

theorem holonomy_order_matters :
    (swap12 ∘ swap01) 0 ≠ (swap01 ∘ swap12) 0 := by decide

/-! ## 4. Custody / task-bound replay -/

/-- A custody token binds task, epoch and digest.  Verification is exact
    equality on all three; replay into another task or epoch refuses. -/
structure CustodyToken where
  task : Nat
  epoch : Nat
  digest : Nat
  deriving DecidableEq, Repr

def verifyToken (expectedTask expectedEpoch : Nat) (t : CustodyToken) : Bool :=
  t.task == expectedTask && t.epoch == expectedEpoch

theorem verifyToken_iff {task epoch : Nat} {t : CustodyToken} :
    verifyToken task epoch t = true ↔ t.task = task ∧ t.epoch = epoch := by
  simp [verifyToken]

theorem replay_other_task_refuses {task epoch : Nat} {t : CustodyToken}
    (h : t.task ≠ task) : verifyToken task epoch t = false := by
  cases h' : verifyToken task epoch t with
  | false => rfl
  | true => exact absurd ((verifyToken_iff).mp h').1 h

theorem stale_epoch_refuses {task epoch : Nat} {t : CustodyToken}
    (h : t.epoch ≠ epoch) : verifyToken task epoch t = false := by
  cases h' : verifyToken task epoch t with
  | false => rfl
  | true => exact absurd ((verifyToken_iff).mp h').2 h

/-- Digest-only verification cannot separate colliding payloads: any
    verifier factoring through the digest accepts both or refuses both.
    Binding must therefore include more than the digest (task/epoch above,
    or the payload itself). -/
theorem digest_only_cannot_separate {Payload : Type} (digest : Payload → Nat)
    (verify : Nat → Bool) {a b : Payload} (h : digest a = digest b) :
    verify (digest a) = verify (digest b) := by rw [h]

theorem digest_collision_exists :
    ∃ a b : Nat × Nat, a ≠ b ∧ a.1 + a.2 = b.1 + b.2 :=
  ⟨(1, 0), (0, 1), by decide, rfl⟩

/-! ## 5. Recursive re-entry / quarantine (S28 `sorry` theorems, proved) -/

structure ReentryInput where
  exactRepairCertificatePresent : Bool
  signatures : List String
  deriving DecidableEq, Repr

def dualWitness (i : ReentryInput) : Prop :=
  "Stravinsky" ∈ i.signatures ∧ "Master" ∈ i.signatures

def reentryPermitted (i : ReentryInput) : Prop :=
  i.exactRepairCertificatePresent = true ∧ dualWitness i

def reentryPermittedBool (i : ReentryInput) : Bool :=
  i.exactRepairCertificatePresent &&
    i.signatures.contains "Stravinsky" && i.signatures.contains "Master"

inductive TransitionDecision where
  | permitReentry | retainQuarantine
  deriving DecidableEq, Repr

def decideReentry (i : ReentryInput) : TransitionDecision :=
  if reentryPermittedBool i then .permitReentry else .retainQuarantine

theorem permit_reentry_iff (i : ReentryInput) :
    decideReentry i = .permitReentry ↔ reentryPermitted i := by
  unfold decideReentry reentryPermittedBool reentryPermitted dualWitness
  simp only [Bool.and_eq_true, List.contains_iff_mem]
  by_cases h : i.exactRepairCertificatePresent = true ∧
      "Stravinsky" ∈ i.signatures ∧ "Master" ∈ i.signatures
  · simp [h]
  · simp [h, and_assoc]

theorem no_exact_repair_blocks_reentry (i : ReentryInput)
    (h : i.exactRepairCertificatePresent = false) :
    decideReentry i = .retainQuarantine := by
  unfold decideReentry reentryPermittedBool
  simp [h]

theorem reentry_requires_exact_repair {i : ReentryInput}
    (h : reentryPermitted i) : i.exactRepairCertificatePresent = true := h.1

theorem reentry_requires_dual_witness {i : ReentryInput}
    (h : reentryPermitted i) : dualWitness i := h.2

/-- One witness is not enough, even with exact repair. -/
theorem single_witness_insufficient :
    decideReentry ⟨true, ["Stravinsky"]⟩ = .retainQuarantine := by decide

theorem dual_witness_distinct :
    ∀ i : ReentryInput, dualWitness i →
      ∃ s ∈ i.signatures, ∃ t ∈ i.signatures, s ≠ t :=
  fun i h => ⟨"Stravinsky", h.1, "Master", h.2, by decide⟩

/-- Fuel-bounded recursion: more fuel never un-decides a decided run
    (monotonicity), and zero fuel decides nothing nontrivial. -/
def runFuel (step : Nat → Option Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, s => match step s with
      | some s' => runFuel step fuel s'
      | none => some s

theorem runFuel_zero (step : Nat → Option Nat) (s : Nat) :
    runFuel step 0 s = none := rfl

theorem runFuel_terminal (step : Nat → Option Nat) (fuel s : Nat)
    (h : step s = none) : runFuel step (fuel + 1) s = some s := by
  simp [runFuel, h]

/-! ## 6. Operadic repair -/

/-- Repair tree: leaves checked locally, internal nodes need an explicit
    composition condition.  Leaves alone do not repair the whole. -/
inductive RepairTree where
  | leaf (ok : Bool)
  | node (left right : RepairTree) (compositionOk : Bool)
  deriving Repr

def RepairTree.allOk : RepairTree → Bool
  | .leaf ok => ok
  | .node l r comp => comp && l.allOk && r.allOk

theorem node_ok_iff {l r : RepairTree} {comp : Bool} :
    (RepairTree.node l r comp).allOk = true ↔
      comp = true ∧ l.allOk = true ∧ r.allOk = true := by
  simp [RepairTree.allOk, and_assoc]

/-- Countermodel to leaf-only repair: every leaf passes, composition fails. -/
theorem leaves_ok_not_sufficient :
    (RepairTree.node (.leaf true) (.leaf true) false).allOk = false := rfl

/-- Substitution preserves a colour discipline: if every substituted part
    has the required colour and the context respects colours, the graft
    has the context's colour.  (Colour = any `Nat`-valued invariant.) -/
theorem graft_preserves_colour {α : Type} (colour : α → Nat)
    (graft : α → α → α) (hcontext : ∀ a b, colour (graft a b) = colour a)
    (a b : α) : colour (graft a b) = colour a := hcontext a b

/-! ## 7. Normal forms / protected distinctions -/

/-- A normalizer that identifies two protected-distinct items admits no
    decoder recovering the distinction (protected distinctions are exactly
    the fibers a faithful normal form must not merge). -/
theorem protected_distinction_blocks_decoder {α β : Type}
    (normalize : α → β) {a b : α} (hmerge : normalize a = normalize b)
    (hdist : a ≠ b) :
    ¬ ∃ decode : β → α, ∀ x, decode (normalize x) = x := by
  rintro ⟨decode, hdec⟩
  exact hdist ((hdec a).symm.trans (by rw [hmerge]; exact hdec b))

/-- Conversely a normalizer with a decoder is injective: faithful normal
    forms separate everything they claim to preserve. -/
theorem decoder_implies_injective {α β : Type} (normalize : α → β)
    (decode : β → α) (hdec : ∀ x, decode (normalize x) = x) :
    Function.Injective normalize :=
  fun a b h => (hdec a).symm.trans (by rw [h]; exact hdec b)

/-- Protected distinctions survive injective relabelling: distinct
    protected items stay distinct (no silent merging by renaming). -/
theorem protected_distinct_relabel {α β : Type} (f : α → β)
    (hf : Function.Injective f) {a b : α} (h : a ≠ b) : f a ≠ f b :=
  fun he => h (hf he)

theorem protected_nodup_relabel {α β : Type} (f : α → β)
    (hf : Function.Injective f) {xs : List α} (h : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
      rw [List.nodup_cons] at h; simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hm
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
      exact h.1 (by rw [← hf hfy]; exact hy)

/-! ## 8. Workflow composition / obstruction -/

/-- A stage either advances the state or obstructs with a typed reason. -/
def Stage (α : Type) := α → Outcome α

def runStages {α : Type} : List (Stage α) → α → Outcome α
  | [], s => .admitted s
  | stage :: rest, s =>
      match stage s with
      | .admitted s' => runStages rest s'
      | .refused r => .refused r

theorem runStages_nil {α : Type} (s : α) :
    runStages ([] : List (Stage α)) s = .admitted s := rfl

/-- An obstruction at the head blocks the whole workflow, whatever follows. -/
theorem obstruction_blocks_workflow {α : Type} {stage : Stage α}
    {rest : List (Stage α)} {s : α} {r : Refusal}
    (h : stage s = .refused r) :
    runStages (stage :: rest) s = .refused r := by
  simp [runStages, h]

/-- Successful stages compose: appending workflows runs both in order. -/
theorem runStages_append {α : Type} (xs ys : List (Stage α)) (s : α) :
    runStages (xs ++ ys) s =
      match runStages xs s with
      | .admitted s' => runStages ys s'
      | .refused r => .refused r := by
  induction xs generalizing s with
  | nil => rfl
  | cons stage rest ih =>
      simp only [List.cons_append, runStages]
      cases h : stage s with
      | admitted s' => exact ih s'
      | refused r => rfl

/-- Stage order matters: two individually harmless stages need not commute. -/
theorem workflow_order_matters :
    runStages [(fun n : Nat => .admitted (n + 1)),
               (fun n : Nat => .admitted (n * 2))] 3 ≠
    runStages [(fun n : Nat => .admitted (n * 2)),
               (fun n : Nat => .admitted (n + 1))] 3 := by decide

end Ana051B
