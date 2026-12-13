import Aleph.«0.0.2.1.0.PrimitiveDifference»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/PrimitivePassage.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Primitive passage: four obstruction gates, their independence, and the passage step

Source. The Omega archive copy of 19L57G1 `lean4/Derivation/PrimitivePassage.lean` at
`45bb09864f9b52ed5ecf66e977ca81f0ed623de7`, held read-only at
`atlas/finite_obstruction_calculus/genesis/lean4/Derivation/PrimitivePassage.lean` (1298 lines,
toolchain v4.35.0, imports `Derivation.PrimDiff` and `Derivation.PrimitiveCore`; a
byte-identical copy is at `research/recovered_sources/external_sources/19L57G1/lean4/Derivation`).
Executable twins used as oracles: TFQM at `127b1519ded2786543d727ecb666dcdf079c1795`,
`code/rust/src/wdp/genesis_passage.rs` (state, events, `enabled`, `step`, `refine_ok`,
`column_ok`, `next_family`) and `code/rust/src/wdp/genesis_carrier.rs` (the bounded reachable
carrier); PFP at `8050c66900899771766f33e8f5fdd200b7dd9120`,
`code/rust/tests/core_wdp/genesis_passage_parity.rs` (gate omission witnesses, the refinement
fixture, the unlicensed proposal fixture). This module is a Lean 4.33 core-only
reconstruction from the statements, not a copy. It imports the canonical `Aleph.«0.0.2.1.0.PrimitiveDifference»` (for
`Irrefl`), in place of the archive's `PrimDiff` and `PrimitiveCore`.

Layers. Formal distinction: the four gates and their independence (`gate_*_independent`),
the two pre-observational readings (`obst_policies_differ`). Operational specification: the
state `PState` (nine stores: `occ`, `asserted`, `wit`, `prot`, `obs`, `budget`, `licensed`,
`refusals`, `halted`), the eleven events `PEvent`, the guarded `step`, `replayP`, the response
menu and the next-event family. Structural obstruction: none beyond the gate countermodels.
Performed witnessing: none; no event here is performed, only specified.

Content. Active obstruction `obstP` reads three stores (`wit`, `prot`, `obs`).
`obstP_factors` states it equals the conjunction of four total gates (`retainedP`,
`protectedP`, `declaredP`, `zeroDeclP`); by itself this is close to definitional. The result
is the independence: for each gate, the other three entail neither that gate nor obstruction
(`gate_zero_independent`, `gate_declared_independent`, `gate_protection_independent`,
`gate_retention_independent`), with the witness table `obst_conditions_independent`. The two
observation gates are never both false (`obs_gates_not_both_false`), so not all sixteen gate
valuations occur. A pre-observational state obstructs nothing (`obst_requires_observation`);
this unfolds a declared policy and is not a necessity statement. The rival reading
`obstEmptyObs` agrees with `obstP` on declared states and differs at one named state.

Reachability (new here). From `genesisP`, protection implies retention
(`protected_sub_retained`), so on reachable states gate 2 entails gate 1
(`retention_gate_entailed_on_reachable`): `gate_retention_independent` holds over arbitrary
`PState` values only, its witness is not reachable. The other three independence statements
hold over reachable states (`gate_zero_independent_reachable`,
`gate_declared_independent_reachable`, `gate_protection_independent_reachable`), with
witnesses given by explicit histories (`reach_witnesses`).

Dynamics. Retention and assertion are append-only (`retention_persists`,
`assertion_persists`); retention needs a prior assertion (`retention_requires_assertion`); the
asserted store of a reachable state is off-diagonal and its relation is `Irrefl`
(`asserted_offdiag`, `asserted_irrefl`). `refineOk` (same-level refinement of a declared
column) and `colOk` (a new column) are the admission predicates. At an obstructed pair with
`i ≠ j` and `i` in bounds the extension family is nonempty (`extension_always_available`), so
either a same-level repair exists or same-level refinement is exhausted on the pair
(`repair_exhausted`) and an extension is proposed (`two_rule`). Proposal is not execution
(`proposal_not_execution`, `budget_gates_execution`). An executed separating column removes
the obstruction (`extension_resolves`). Refusal is an inert record (`refusal_object_inert`,
`refusal_not_terminal`); `halt` is absorbing (`terminal_absorbing`).

Disabled-event convention. `step` treats a disabled event as an inert identity:
`step_of_disabled` states that when the Rust-twin availability predicate `enabledP` is false
the successor is the state itself. The TFQM carrier (`genesis_carrier.rs`) instead sends a
disabled event to an unavailable transition (a sink). The two conventions give different
behavioural quotients: `availability_invisible_in_step` exhibits a state with one enabled and
one disabled event that both return the state unchanged, so availability is not readable from
`step` here, while it is observable in the carrier. Quotients built from this `step` do not
match carrier receipts that record availability.

Admissions: `S0_lean_core_host`; `M3_step_history_dynamics` (events, `step`, `replayP`);
`S1_off_diagonal_pair_witness` (the assertion guard `wfPair`); the chosen carrier (positions
are `Nat` indices below `occ.length`, stores are lists, columns are lists of positions, `obs`
is `Option`, `none` meaning pre-observational); the declared policy `none => false` in
`obstP`; the declared convention `none => true` for gate 4 (`zeroDeclP`); the inert-identity
convention for disabled events; `DecidableEq` on `Nat`, pairs and lists.

Restated against the archive: (1) `extension_always_available`, `two_rule`,
`nextFamilyP_nonempty` and `nextFamilyP_complete_*` drop the archive's hypothesis
`(i, j) ∈ s.prot`, which follows from obstruction (`gates_of_obst`). (2) `extension_resolves`
drops the hypothesis `s.obs = some cols`, which follows from `colOk s c = true`;
`retention_requires_assertion`, `proposal_not_execution` and `budget_gates_execution` drop the
hypothesis `s.halted = false`, which the statements do not need (a halted state is inert). (3) The
archive's transport into `PrimitiveCore.Setting` and candidate A is restated as: the asserted
relation of a reachable state is `OmegaCodex.PrimitiveDifference.Irrefl` (`asserted_irrefl`).
The archive's designated-pair conjunct restates its own membership hypothesis and is dropped.
(5) The archive's `two_rule` concludes from the extension side alone and never inspects the
repair family; here its second branch carries same-level exhaustion (`repair_exhausted`, via
`menu_complete`). (4) The reachability restriction of gate 1 independence is new.

Not carried: the archive's definitional `obstP_strict_factors` and `wit_independent_of_obs`
(rfl on a definition or field), `no_outside_operational` and `replay_deterministic`
(congruence from an equality hypothesis), `quotient_no_recovery` (a rewrite, another topic)
and `obst_diverges_when_undeclared` (the archive itself marks it as not evidence; its content
is `obst_policies_differ`), `assertion_not_retained` (covered by `kernel_enters_preretained`)
and `no_protection_no_obstruction` (covered by row 3 of `obst_conditions_independent`). The
thirteen-arrow station chain is prose in the archive and is not
carried. The Rust resource bounds (`within_cells`, `max_candidates`) and the behavioural
quotient of the carrier are not modelled. No minimum or bound is claimed.
-/

namespace WitnessedDifference.PrimitivePassage

/-! ## State and events -/

/-- The passage state: nine separate stores. -/
structure PState where
  occ : List Nat
  asserted : List (Nat × Nat)
  wit : List (Nat × Nat)
  prot : List (Nat × Nat)
  obs : Option (List (List Nat))
  budget : Nat
  licensed : Bool
  refusals : List (Nat × Nat)
  halted : Bool
deriving Repr, DecidableEq

/-- The empty, licensed, pre-observational start state. -/
def genesisP : PState :=
  { occ := [], asserted := [], wit := [], prot := [], obs := none,
    budget := 0, licensed := true, refusals := [], halted := false }

/-- The eleven events. -/
inductive PEvent where
  | admitOcc (t : Nat)
  | assertWit (i j : Nat)
  | admitWit (i j : Nat)
  | protect (i j : Nat)
  | declareObs
  | refineCol (v : List Nat) (p : Nat)
  | addCol (c : List Nat)
  | refuse (i j : Nat)
  | setBudget (n : Nat)
  | setLicense (b : Bool)
  | halt
deriving Repr, DecidableEq

/-! ## Observation -/

/-- A column separates two positions when exactly one of them is in it. -/
def sepCol (c : List Nat) (i j : Nat) : Bool :=
  (decide (i ∈ c)) != (decide (j ∈ c))

/-- Some declared column separates the pair. -/
def sepP (cols : List (List Nat)) (i j : Nat) : Bool :=
  cols.any (fun c => sepCol c i j)

/-- The zero relation of a declared observation: no declared column separates. -/
def zeroP (cols : List (List Nat)) (i j : Nat) : Bool :=
  !sepP cols i j

theorem zeroP_cons (c : List Nat) (rest : List (List Nat)) (i j : Nat) :
    zeroP (c :: rest) i j = ((!sepCol c i j) && zeroP rest i j) := by
  simp [zeroP, sepP, List.any_cons, Bool.not_or]

/-! ## Active obstruction and the four gates -/

/-- Active obstruction: retained, protected, and an observation is declared that does not
separate the pair. The `none => false` branch is a declared policy. -/
def obstP (s : PState) (i j : Nat) : Bool :=
  (decide ((i, j) ∈ s.wit)) && (decide ((i, j) ∈ s.prot))
    && (match s.obs with
        | none => false
        | some cols => zeroP cols i j)

/-- Gate 1: retained. -/
def retainedP (s : PState) (i j : Nat) : Bool := decide ((i, j) ∈ s.wit)

/-- Gate 2: protected. -/
def protectedP (s : PState) (i j : Nat) : Bool := decide ((i, j) ∈ s.prot)

/-- Gate 3: an observation is declared. -/
def declaredP (s : PState) : Bool :=
  match s.obs with
  | none => false
  | some _ => true

/-- Gate 4: the declared observation does not separate the pair; `true` on a
pre-observational state (declared convention). -/
def zeroDeclP (s : PState) (i j : Nat) : Bool :=
  match s.obs with
  | none => true
  | some cols => zeroP cols i j

/-- The alternative gate 4, `false` before any declaration. -/
def zeroStrictP (s : PState) (i j : Nat) : Bool :=
  match s.obs with
  | none => false
  | some cols => zeroP cols i j

/-- The four-gate factorization of `obstP`. Close to definitional; cite it with the
independence theorems. -/
theorem obstP_factors (s : PState) (i j : Nat) :
    obstP s i j =
      (retainedP s i j && protectedP s i j && declaredP s && zeroDeclP s i j) := by
  unfold obstP retainedP protectedP declaredP zeroDeclP
  cases s.obs with
  | none => simp
  | some cols => simp

/-- All four gates give obstruction, at every state and pair. -/
theorem obst_of_gates (s : PState) (i j : Nat)
    (h1 : retainedP s i j = true) (h2 : protectedP s i j = true)
    (h3 : declaredP s = true) (h4 : zeroDeclP s i j = true) :
    obstP s i j = true := by
  rw [obstP_factors, h1, h2, h3, h4]
  rfl

/-- Obstruction gives each of the four gates. -/
theorem gates_of_obst (s : PState) (i j : Nat) (h : obstP s i j = true) :
    retainedP s i j = true ∧ protectedP s i j = true
      ∧ declaredP s = true ∧ zeroDeclP s i j = true := by
  rw [obstP_factors] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

/-- Obstruction reads at most `wit`, `prot` and `obs`. -/
theorem obstP_reads_three_stores (s t : PState) (i j : Nat)
    (hw : s.wit = t.wit) (hp : s.prot = t.prot) (ho : s.obs = t.obs) :
    obstP s i j = obstP t i j := by
  unfold obstP
  rw [hw, hp, ho]

/-- Before any declaration, gate 3 is false and gate 4 is true. -/
theorem undeclared_gates (s : PState) (i j : Nat) (h : s.obs = none) :
    declaredP s = false ∧ zeroDeclP s i j = true := by
  unfold declaredP zeroDeclP
  rw [h]
  exact ⟨rfl, rfl⟩

/-- Gates 3 and 4 are never both false: the gates are not jointly free. -/
theorem obs_gates_not_both_false (s : PState) (i j : Nat) :
    (declaredP s || zeroDeclP s i j) = true := by
  unfold declaredP zeroDeclP
  cases s.obs with
  | none => rfl
  | some _ => rfl

/-- Under the alternative convention gate 4 entails gate 3. -/
theorem strict_gate_entails_declared (s : PState) (i j : Nat)
    (h : zeroStrictP s i j = true) : declaredP s = true := by
  unfold zeroStrictP at h
  unfold declaredP
  cases ho : s.obs with
  | none => rw [ho] at h; cases h
  | some _ => rfl

/-- A pre-observational state obstructs nothing (unfolds the declared policy). -/
theorem obst_requires_observation (s : PState) (i j : Nat) (h : s.obs = none) :
    obstP s i j = false := by
  unfold obstP
  rw [h]
  simp

/-- On a declared state obstruction is retained, protected and zero on the columns. -/
theorem obst_agrees_when_declared (s : PState) (cols : List (List Nat))
    (h : s.obs = some cols) (i j : Nat) :
    obstP s i j =
      ((decide ((i, j) ∈ s.wit)) && (decide ((i, j) ∈ s.prot)) && zeroP cols i j) := by
  unfold obstP
  rw [h]

/-- The rival reading: a pre-observational state as an observation with no columns. -/
def obstEmptyObs (s : PState) (i j : Nat) : Bool :=
  (decide ((i, j) ∈ s.wit)) && (decide ((i, j) ∈ s.prot))
    && (match s.obs with
        | none => zeroP [] i j
        | some cols => zeroP cols i j)

theorem obst_policies_agree_when_declared (s : PState) (cols : List (List Nat))
    (h : s.obs = some cols) (i j : Nat) : obstP s i j = obstEmptyObs s i j := by
  unfold obstP obstEmptyObs
  rw [h]

/-- A retained, protected, pre-observational state. -/
def preRetainedObstructed : PState :=
  { occ := [0, 1], asserted := [(0, 1)], wit := [(0, 1)], prot := [(0, 1)],
    obs := none, budget := 0, licensed := true, refusals := [], halted := false }

/-- The two readings differ at one named state. -/
theorem obst_policies_differ :
    obstEmptyObs preRetainedObstructed 0 1 = true ∧
      obstP preRetainedObstructed 0 1 = false := by
  constructor <;> decide

/-! ## Gate omission witnesses -/

def gateWitnessNoZero : PState :=
  { occ := [0, 1], asserted := [(0, 1)], wit := [(0, 1)], prot := [(0, 1)],
    obs := some [[0]], budget := 0, licensed := true, refusals := [], halted := false }

def gateWitnessNoDeclaration : PState :=
  { occ := [0, 1], asserted := [(0, 1)], wit := [(0, 1)], prot := [(0, 1)],
    obs := none, budget := 0, licensed := true, refusals := [], halted := false }

def gateWitnessNoProtection : PState :=
  { occ := [0, 1], asserted := [(0, 1)], wit := [(0, 1)], prot := [],
    obs := some [], budget := 0, licensed := true, refusals := [], halted := false }

def gateWitnessNoRetention : PState :=
  { occ := [0, 1], asserted := [(0, 1)], wit := [], prot := [(0, 1)],
    obs := some [], budget := 0, licensed := true, refusals := [], halted := false }

def gateWitnessAll : PState :=
  { occ := [0, 1], asserted := [(0, 1)], wit := [(0, 1)], prot := [(0, 1)],
    obs := some [], budget := 0, licensed := true, refusals := [], halted := false }

/-- The witness table: each of the first four states fails exactly one gate and is not
obstructed; the fifth passes all four and is obstructed. -/
theorem obst_conditions_independent :
    (retainedP gateWitnessNoZero 0 1 = true ∧ protectedP gateWitnessNoZero 0 1 = true
      ∧ declaredP gateWitnessNoZero = true ∧ zeroDeclP gateWitnessNoZero 0 1 = false
      ∧ obstP gateWitnessNoZero 0 1 = false) ∧
    (retainedP gateWitnessNoDeclaration 0 1 = true
      ∧ protectedP gateWitnessNoDeclaration 0 1 = true
      ∧ declaredP gateWitnessNoDeclaration = false
      ∧ zeroDeclP gateWitnessNoDeclaration 0 1 = true
      ∧ obstP gateWitnessNoDeclaration 0 1 = false) ∧
    (retainedP gateWitnessNoProtection 0 1 = true
      ∧ protectedP gateWitnessNoProtection 0 1 = false
      ∧ declaredP gateWitnessNoProtection = true
      ∧ zeroDeclP gateWitnessNoProtection 0 1 = true
      ∧ obstP gateWitnessNoProtection 0 1 = false) ∧
    (retainedP gateWitnessNoRetention 0 1 = false
      ∧ protectedP gateWitnessNoRetention 0 1 = true
      ∧ declaredP gateWitnessNoRetention = true
      ∧ zeroDeclP gateWitnessNoRetention 0 1 = true
      ∧ obstP gateWitnessNoRetention 0 1 = false) ∧
    (retainedP gateWitnessAll 0 1 = true ∧ protectedP gateWitnessAll 0 1 = true
      ∧ declaredP gateWitnessAll = true ∧ zeroDeclP gateWitnessAll 0 1 = true
      ∧ obstP gateWitnessAll 0 1 = true) := by
  decide

/-- Gate 4 does not follow from gates 1-3, and gates 1-3 do not give obstruction. -/
theorem gate_zero_independent :
    (¬ ∀ (s : PState) (i j : Nat), retainedP s i j = true → protectedP s i j = true →
        declaredP s = true → zeroDeclP s i j = true) ∧
    (¬ ∀ (s : PState) (i j : Nat), retainedP s i j = true → protectedP s i j = true →
        declaredP s = true → obstP s i j = true) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h gateWitnessNoZero 0 1 (by decide) (by decide) (by decide)
    exact absurd this (by decide)
  · have := h gateWitnessNoZero 0 1 (by decide) (by decide) (by decide)
    exact absurd this (by decide)

/-- Gate 3 does not follow from gates 1, 2, 4, and those do not give obstruction. -/
theorem gate_declared_independent :
    (¬ ∀ (s : PState) (i j : Nat), retainedP s i j = true → protectedP s i j = true →
        zeroDeclP s i j = true → declaredP s = true) ∧
    (¬ ∀ (s : PState) (i j : Nat), retainedP s i j = true → protectedP s i j = true →
        zeroDeclP s i j = true → obstP s i j = true) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h gateWitnessNoDeclaration 0 1 (by decide) (by decide) (by decide)
    exact absurd this (by decide)
  · have := h gateWitnessNoDeclaration 0 1 (by decide) (by decide) (by decide)
    exact absurd this (by decide)

/-- Gate 2 does not follow from gates 1, 3, 4, and those do not give obstruction. -/
theorem gate_protection_independent :
    (¬ ∀ (s : PState) (i j : Nat), retainedP s i j = true → declaredP s = true →
        zeroDeclP s i j = true → protectedP s i j = true) ∧
    (¬ ∀ (s : PState) (i j : Nat), retainedP s i j = true → declaredP s = true →
        zeroDeclP s i j = true → obstP s i j = true) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h gateWitnessNoProtection 0 1 (by decide) (by decide) (by decide)
    exact absurd this (by decide)
  · have := h gateWitnessNoProtection 0 1 (by decide) (by decide) (by decide)
    exact absurd this (by decide)

/-- Gate 1 does not follow from gates 2-4 over arbitrary states, and those do not give
obstruction. Its witness is not reachable (`retention_gate_entailed_on_reachable`). -/
theorem gate_retention_independent :
    (¬ ∀ (s : PState) (i j : Nat), protectedP s i j = true → declaredP s = true →
        zeroDeclP s i j = true → retainedP s i j = true) ∧
    (¬ ∀ (s : PState) (i j : Nat), protectedP s i j = true → declaredP s = true →
        zeroDeclP s i j = true → obstP s i j = true) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h gateWitnessNoRetention 0 1 (by decide) (by decide) (by decide)
    exact absurd this (by decide)
  · have := h gateWitnessNoRetention 0 1 (by decide) (by decide) (by decide)
    exact absurd this (by decide)

/-! ## The step function -/

/-- A pair of distinct admitted positions. -/
def wfPair (s : PState) (i j : Nat) : Bool :=
  (i != j) && (decide (i < s.occ.length)) && (decide (j < s.occ.length))

/-- Refine the declared column `v` by the point `p`. -/
def refineCols (cols : List (List Nat)) (v : List Nat) (p : Nat) : List (List Nat) :=
  cols.map (fun c => if c = v then p :: c else c)

/-- Same-level refinement: `v` is declared, `p` is in bounds and new to `v`, the refined
column separates some obstructed protected pair, and no protected separation is lost. -/
def refineOk (s : PState) (v : List Nat) (p : Nat) : Bool :=
  match s.obs with
  | none => false
  | some cols =>
      (decide (v ∈ cols)) && (decide (p < s.occ.length)) && !(decide (p ∈ v))
        && (s.prot.any (fun r => obstP s r.1 r.2 && sepCol (p :: v) r.1 r.2))
        && (s.prot.all (fun r => !sepP cols r.1 r.2 || sepP (refineCols cols v p) r.1 r.2))

/-- A new column: in bounds, not declared, separating some obstructed protected pair. -/
def colOk (s : PState) (c : List Nat) : Bool :=
  match s.obs with
  | none => false
  | some cols =>
      c.all (fun p => decide (p < s.occ.length)) && !(decide (c ∈ cols))
        && (s.prot.any (fun r => obstP s r.1 r.2 && sepCol c r.1 r.2))

/-- The guarded step. A guard that fails leaves the state unchanged. -/
def step (s : PState) : PEvent → PState
  | .admitOcc t =>
      if s.halted then s
      else if t ∈ s.occ then s else { s with occ := s.occ ++ [t] }
  | .assertWit i j =>
      if s.halted then s
      else if wfPair s i j && !(decide ((i, j) ∈ s.asserted)) then
        { s with asserted := s.asserted ++ [(i, j)] }
      else s
  | .admitWit i j =>
      if s.halted then s
      else if wfPair s i j && (decide ((i, j) ∈ s.asserted)) && !(decide ((i, j) ∈ s.wit)) then
        { s with wit := s.wit ++ [(i, j)] }
      else s
  | .protect i j =>
      if s.halted then s
      else if (decide ((i, j) ∈ s.wit)) && !(decide ((i, j) ∈ s.prot)) then
        { s with prot := s.prot ++ [(i, j)] }
      else s
  | .declareObs =>
      if s.halted then s
      else match s.obs with
        | none => { s with obs := some [] }
        | some _ => s
  | .refineCol v p =>
      if s.halted then s
      else if refineOk s v p && decide (0 < s.budget) then
        match s.obs with
        | none => s
        | some cols => { s with obs := some (refineCols cols v p), budget := s.budget - 1 }
      else s
  | .addCol c =>
      if s.halted then s
      else if colOk s c && s.licensed && decide (0 < s.budget) then
        match s.obs with
        | none => s
        | some cols => { s with obs := some (cols ++ [c]), budget := s.budget - 1 }
      else s
  | .refuse i j =>
      if s.halted then s
      else if obstP s i j && !(decide ((i, j) ∈ s.refusals)) then
        { s with refusals := s.refusals ++ [(i, j)] }
      else s
  | .setBudget n => if s.halted then s else { s with budget := n }
  | .setLicense b => if s.halted then s else { s with licensed := b }
  | .halt => { s with halted := true }

/-- Replay a history from a state. -/
def replayP (h : List PEvent) (s : PState) : PState := h.foldl step s

theorem replay_append (h1 h2 : List PEvent) (s : PState) :
    replayP (h1 ++ h2) s = replayP h2 (replayP h1 s) := by
  simp [replayP, List.foldl_append]

/-! ## Disabled events: the inert-identity convention -/

/-- Availability, as in the TFQM twin `enabled`: `halt` is always available, nothing else on
a halted state, otherwise the event's own guard without the duplicate checks. -/
def enabledP (s : PState) : PEvent → Bool
  | .halt => true
  | .admitOcc _ => !s.halted
  | .declareObs => !s.halted
  | .setBudget _ => !s.halted
  | .setLicense _ => !s.halted
  | .assertWit i j => !s.halted && wfPair s i j
  | .admitWit i j => !s.halted && wfPair s i j && decide ((i, j) ∈ s.asserted)
  | .protect i j => !s.halted && decide ((i, j) ∈ s.wit)
  | .refineCol v p => !s.halted && refineOk s v p && decide (0 < s.budget)
  | .addCol c => !s.halted && colOk s c && s.licensed && decide (0 < s.budget)
  | .refuse i j => !s.halted && obstP s i j

/-- A disabled event leaves the state unchanged. -/
theorem step_of_disabled (s : PState) (e : PEvent) (h : enabledP s e = false) :
    step s e = s := by
  cases hh : s.halted with
  | true =>
      cases e <;> simp [enabledP, hh] at h
      all_goals simp [step, hh]
  | false =>
      cases e <;> simp [enabledP, hh] at h <;> simp [step, hh] <;> simp_all

/-- Availability is not readable from `step`: at `availabilityFixture` the enabled event
`admitOcc 0` and the disabled event `assertWit 0 0` both return the state unchanged. -/
def availabilityFixture : PState :=
  { occ := [0], asserted := [], wit := [], prot := [], obs := none,
    budget := 0, licensed := true, refusals := [], halted := false }

theorem availability_invisible_in_step :
    enabledP availabilityFixture (.admitOcc 0) = true ∧
      enabledP availabilityFixture (.assertWit 0 0) = false ∧
      step availabilityFixture (.admitOcc 0) = availabilityFixture ∧
      step availabilityFixture (.assertWit 0 0) = availabilityFixture := by
  decide

/-! ## Persistence and invariants -/

theorem retention_persists (s : PState) (e : PEvent) (i j : Nat)
    (h : (i, j) ∈ s.wit) : (i, j) ∈ (step s e).wit := by
  cases e <;> simp only [step] <;> repeat' split
  all_goals first
    | exact h
    | exact List.mem_append_left _ h

theorem assertion_persists (s : PState) (e : PEvent) (i j : Nat)
    (h : (i, j) ∈ s.asserted) : (i, j) ∈ (step s e).asserted := by
  cases e <;> simp only [step] <;> repeat' split
  all_goals first
    | exact h
    | exact List.mem_append_left _ h

/-- With the pair unasserted, the retention event is inert (halted or not). -/
theorem retention_requires_assertion (s : PState) (i j : Nat) (h : (i, j) ∉ s.asserted) :
    step s (.admitWit i j) = s := by
  cases hh : s.halted <;> simp [step, hh, h]

theorem asserted_offdiag_step (s : PState) (hinv : ∀ p ∈ s.asserted, p.1 ≠ p.2)
    (e : PEvent) : ∀ p ∈ (step s e).asserted, p.1 ≠ p.2 := by
  cases e with
  | assertWit i j =>
      simp only [step]
      split
      · exact hinv
      · split
        · rename_i hg
          intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact hinv p hp
          · rw [List.mem_singleton.mp hp]
            simp only [wfPair, Bool.and_eq_true, bne_iff_ne] at hg
            exact hg.1.1.1
        · exact hinv
  | _ =>
      simp only [step] <;> repeat' split
      all_goals exact hinv

theorem asserted_offdiag (h : List PEvent) :
    ∀ p ∈ (replayP h genesisP).asserted, p.1 ≠ p.2 := by
  suffices hgen : ∀ (s : PState), (∀ p ∈ s.asserted, p.1 ≠ p.2) →
      ∀ p ∈ (replayP h s).asserted, p.1 ≠ p.2 from
    hgen genesisP (fun p hp => nomatch hp)
  induction h with
  | nil => intro s hs; exact hs
  | cons e rest ih => intro s hs; exact ih (step s e) (asserted_offdiag_step s hs e)

theorem retained_sub_asserted_step (s : PState) (hinv : ∀ p ∈ s.wit, p ∈ s.asserted)
    (e : PEvent) : ∀ p ∈ (step s e).wit, p ∈ (step s e).asserted := by
  cases e with
  | admitWit i j =>
      simp only [step]
      split
      · exact hinv
      · split
        · rename_i hg
          intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact hinv p hp
          · rw [List.mem_singleton.mp hp]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
            exact hg.1.2
        · exact hinv
  | assertWit i j =>
      simp only [step]
      split
      · exact hinv
      · split
        · intro p hp
          exact List.mem_append_left _ (hinv p hp)
        · exact hinv
  | _ =>
      simp only [step] <;> repeat' split
      all_goals exact hinv

theorem retained_sub_asserted (h : List PEvent) :
    ∀ p ∈ (replayP h genesisP).wit, p ∈ (replayP h genesisP).asserted := by
  suffices hgen : ∀ (s : PState), (∀ p ∈ s.wit, p ∈ s.asserted) →
      ∀ p ∈ (replayP h s).wit, p ∈ (replayP h s).asserted from
    hgen genesisP (fun p hp => nomatch hp)
  induction h with
  | nil => intro s hs; exact hs
  | cons e rest ih => intro s hs; exact ih (step s e) (retained_sub_asserted_step s hs e)

/-- One step keeps every protected pair retained. -/
theorem protected_sub_retained_step (s : PState) (hinv : ∀ p ∈ s.prot, p ∈ s.wit)
    (e : PEvent) : ∀ p ∈ (step s e).prot, p ∈ (step s e).wit := by
  cases e with
  | protect i j =>
      simp only [step]
      split
      · exact hinv
      · split
        · rename_i hg
          intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact hinv p hp
          · rw [List.mem_singleton.mp hp]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
            exact hg.1
        · exact hinv
  | admitWit i j =>
      simp only [step]
      split
      · exact hinv
      · split
        · intro p hp
          exact List.mem_append_left _ (hinv p hp)
        · exact hinv
  | _ =>
      simp only [step] <;> repeat' split
      all_goals exact hinv

/-- From genesis every protected pair is retained. -/
theorem protected_sub_retained (h : List PEvent) :
    ∀ p ∈ (replayP h genesisP).prot, p ∈ (replayP h genesisP).wit := by
  suffices hgen : ∀ (s : PState), (∀ p ∈ s.prot, p ∈ s.wit) →
      ∀ p ∈ (replayP h s).prot, p ∈ (replayP h s).wit from
    hgen genesisP (fun p hp => nomatch hp)
  induction h with
  | nil => intro s hs; exact hs
  | cons e rest ih => intro s hs; exact ih (step s e) (protected_sub_retained_step s hs e)

/-! ## Gate independence on reachable states -/

/-- On reachable states gate 2 entails gate 1. -/
theorem retention_gate_entailed_on_reachable (h : List PEvent) (i j : Nat)
    (hp : protectedP (replayP h genesisP) i j = true) :
    retainedP (replayP h genesisP) i j = true := by
  unfold protectedP at hp
  unfold retainedP
  exact decide_eq_true (protected_sub_retained h (i, j) (of_decide_eq_true hp))

def histAll : List PEvent :=
  [.admitOcc 0, .admitOcc 1, .assertWit 0 1, .admitWit 0 1, .protect 0 1, .declareObs]

def histNoDeclaration : List PEvent :=
  [.admitOcc 0, .admitOcc 1, .assertWit 0 1, .admitWit 0 1, .protect 0 1]

def histNoProtection : List PEvent :=
  [.admitOcc 0, .admitOcc 1, .assertWit 0 1, .admitWit 0 1, .declareObs]

def histNoZero : List PEvent := histAll ++ [.setBudget 1, .addCol [0]]

/-- Four of the five witness states are reachable, by explicit histories. -/
theorem reach_witnesses :
    replayP histAll genesisP = gateWitnessAll ∧
      replayP histNoDeclaration genesisP = gateWitnessNoDeclaration ∧
      replayP histNoProtection genesisP = gateWitnessNoProtection ∧
      replayP histNoZero genesisP = gateWitnessNoZero := by
  decide

theorem gate_zero_independent_reachable :
    (¬ ∀ (h : List PEvent) (i j : Nat), retainedP (replayP h genesisP) i j = true →
        protectedP (replayP h genesisP) i j = true → declaredP (replayP h genesisP) = true →
        zeroDeclP (replayP h genesisP) i j = true) ∧
    (¬ ∀ (h : List PEvent) (i j : Nat), retainedP (replayP h genesisP) i j = true →
        protectedP (replayP h genesisP) i j = true → declaredP (replayP h genesisP) = true →
        obstP (replayP h genesisP) i j = true) := by
  have hr := reach_witnesses.2.2.2
  refine ⟨fun H => ?_, fun H => ?_⟩
  · have := H histNoZero 0 1
    rw [hr] at this
    exact absurd (this (by decide) (by decide) (by decide)) (by decide)
  · have := H histNoZero 0 1
    rw [hr] at this
    exact absurd (this (by decide) (by decide) (by decide)) (by decide)

theorem gate_declared_independent_reachable :
    (¬ ∀ (h : List PEvent) (i j : Nat), retainedP (replayP h genesisP) i j = true →
        protectedP (replayP h genesisP) i j = true →
        zeroDeclP (replayP h genesisP) i j = true → declaredP (replayP h genesisP) = true) ∧
    (¬ ∀ (h : List PEvent) (i j : Nat), retainedP (replayP h genesisP) i j = true →
        protectedP (replayP h genesisP) i j = true →
        zeroDeclP (replayP h genesisP) i j = true → obstP (replayP h genesisP) i j = true) := by
  have hr := reach_witnesses.2.1
  refine ⟨fun H => ?_, fun H => ?_⟩
  · have := H histNoDeclaration 0 1
    rw [hr] at this
    exact absurd (this (by decide) (by decide) (by decide)) (by decide)
  · have := H histNoDeclaration 0 1
    rw [hr] at this
    exact absurd (this (by decide) (by decide) (by decide)) (by decide)

theorem gate_protection_independent_reachable :
    (¬ ∀ (h : List PEvent) (i j : Nat), retainedP (replayP h genesisP) i j = true →
        declaredP (replayP h genesisP) = true →
        zeroDeclP (replayP h genesisP) i j = true → protectedP (replayP h genesisP) i j = true) ∧
    (¬ ∀ (h : List PEvent) (i j : Nat), retainedP (replayP h genesisP) i j = true →
        declaredP (replayP h genesisP) = true →
        zeroDeclP (replayP h genesisP) i j = true → obstP (replayP h genesisP) i j = true) := by
  have hr := reach_witnesses.2.2.1
  refine ⟨fun H => ?_, fun H => ?_⟩
  · have := H histNoProtection 0 1
    rw [hr] at this
    exact absurd (this (by decide) (by decide) (by decide)) (by decide)
  · have := H histNoProtection 0 1
    rw [hr] at this
    exact absurd (this (by decide) (by decide) (by decide)) (by decide)

/-! ## The asserted relation of a reachable state -/

/-- The relation carried by the asserted store. -/
def assertedRel (s : PState) (x y : Nat) : Prop := (x, y) ∈ s.asserted

/-- On a reachable state the asserted relation is irreflexive. -/
theorem asserted_irrefl (h : List PEvent) :
    OmegaCodex.PrimitiveDifference.Irrefl (assertedRel (replayP h genesisP)) :=
  fun x hx => asserted_offdiag h (x, x) hx rfl

def preRetained : PState :=
  replayP [.admitOcc 0, .admitOcc 1, .assertWit 0 1] genesisP

/-- The two-position difference is asserted before anything is retained. -/
theorem kernel_enters_preretained :
    assertedRel preRetained 0 1 ∧
      OmegaCodex.PrimitiveDifference.Irrefl (assertedRel preRetained) ∧
      preRetained.wit = [] :=
  ⟨show (0, 1) ∈ preRetained.asserted by decide, asserted_irrefl _, by decide⟩

/-- Occurrence admission alone asserts and retains nothing. -/
theorem retention_not_free :
    (replayP [.admitOcc 0, .admitOcc 1] genesisP).asserted = [] ∧
      (replayP [.admitOcc 0, .admitOcc 1] genesisP).wit = [] := by
  decide

theorem retention_completes : (step preRetained (.admitWit 0 1)).wit = [(0, 1)] := by
  decide

/-- Witness admission never creates protection. -/
theorem witness_no_protection (s : PState) (i j : Nat) :
    (step s (.admitWit i j)).prot = s.prot := by
  simp only [step]
  repeat' split
  all_goals rfl

/-! ## The zero relation is an equivalence -/

theorem sepCol_irrefl (c : List Nat) (i : Nat) : sepCol c i i = false := by
  unfold sepCol
  cases decide (i ∈ c) <;> rfl

theorem sepCol_symm (c : List Nat) (i j : Nat) : sepCol c i j = sepCol c j i := by
  unfold sepCol
  cases decide (i ∈ c) <;> cases decide (j ∈ c) <;> rfl

theorem sepCol_trans (c : List Nat) (i j k : Nat)
    (h1 : sepCol c i j = false) (h2 : sepCol c j k = false) : sepCol c i k = false := by
  revert h1 h2
  unfold sepCol
  generalize decide (i ∈ c) = a
  generalize decide (j ∈ c) = b
  generalize decide (k ∈ c) = d
  cases a <;> cases b <;> cases d <;> decide

theorem zero_refl (cols : List (List Nat)) (i : Nat) : zeroP cols i i = true := by
  induction cols with
  | nil => rfl
  | cons c rest ih => rw [zeroP_cons, sepCol_irrefl, ih]; rfl

theorem zero_symm (cols : List (List Nat)) (i j : Nat) : zeroP cols i j = zeroP cols j i := by
  induction cols with
  | nil => rfl
  | cons c rest ih => rw [zeroP_cons, zeroP_cons, sepCol_symm, ih]

theorem zero_trans (cols : List (List Nat)) (i j k : Nat)
    (hij : zeroP cols i j = true) (hjk : zeroP cols j k = true) : zeroP cols i k = true := by
  induction cols with
  | nil => rfl
  | cons c rest ih =>
      rw [zeroP_cons] at hij hjk ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hij hjk
      rw [sepCol_trans c i j k hij.1 hjk.1, ih hij.2 hjk.2]
      rfl

/-! ## Responses: repair, extension, the two-rule -/

/-- Every declared column paired with every in-bounds point. -/
def responseMenu (s : PState) : List (List Nat × Nat) :=
  match s.obs with
  | none => []
  | some cols => cols.flatMap fun v => (List.range s.occ.length).map fun p => (v, p)

/-- Accepted same-level moves whose refined observation separates the pair. -/
def repairFamily (s : PState) (i j : Nat) : List (List Nat × Nat) :=
  (responseMenu s).filter fun m =>
    refineOk s m.1 m.2
      && (match s.obs with
          | none => false
          | some cols => sepP (refineCols cols m.1 m.2) i j)

theorem menu_complete (s : PState) (cols : List (List Nat)) (h : s.obs = some cols)
    (v : List Nat) (p : Nat) (hv : v ∈ cols) (hp : p < s.occ.length) :
    (v, p) ∈ responseMenu s := by
  unfold responseMenu
  rw [h]
  exact List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩⟩

/-- Singleton columns over admitted positions that are accepted and separate the pair. -/
def extensionProposals (s : PState) (i j : Nat) : List (List Nat) :=
  ((List.range s.occ.length).map (fun p => [p])).filter fun c => colOk s c && sepCol c i j

theorem sepCol_singleton (i j : Nat) (hij : i ≠ j) : sepCol [i] i j = true := by
  have hj : j ∉ [i] := fun hm => hij (List.mem_singleton.mp hm).symm
  simp [sepCol, hj]

/-- At an obstructed pair with distinct endpoints and the first in bounds, the singleton
column on the first endpoint is an extension proposal. -/
theorem extension_always_available (s : PState) (i j : Nat)
    (hobst : obstP s i j = true) (hij : i ≠ j) (hi : i < s.occ.length) :
    [i] ∈ extensionProposals s i j := by
  have hprot : (i, j) ∈ s.prot := of_decide_eq_true (gates_of_obst s i j hobst).2.1
  have hsep := sepCol_singleton i j hij
  cases hcols : s.obs with
  | none =>
      rw [obst_requires_observation s i j hcols] at hobst
      cases hobst
  | some cols =>
      have hz : zeroP cols i j = true := by
        have h4 := (gates_of_obst s i j hobst).2.2.2
        unfold zeroDeclP at h4
        rw [hcols] at h4
        exact h4
      have hfresh : [i] ∉ cols := by
        intro hmem
        have : sepP cols i j = true := List.any_eq_true.mpr ⟨[i], hmem, hsep⟩
        unfold zeroP at hz
        rw [this] at hz
        cases hz
      have hcolok : colOk s [i] = true := by
        unfold colOk
        rw [hcols]
        have h1 : ([i].all fun p => decide (p < s.occ.length)) = true := by
          simp [hi]
        have h3 : (s.prot.any fun r => obstP s r.1 r.2 && sepCol [i] r.1 r.2) = true :=
          List.any_eq_true.mpr ⟨(i, j), hprot, by
            show (obstP s i j && sepCol [i] i j) = true
            rw [hobst, hsep]; rfl⟩
        rw [h1]
        dsimp only
        rw [decide_eq_false hfresh, h3]
        rfl
      unfold extensionProposals
      apply List.mem_filter.mpr
      refine ⟨List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, ?_⟩
      rw [hcolok, hsep]
      rfl

/-- Same-level exhaustion: if the repair family is empty, no accepted refinement separates
the pair. Acceptance already places `v` among the declared columns and `p` in bounds. -/
theorem repair_exhausted (s : PState) (i j : Nat) (cols : List (List Nat))
    (hcols : s.obs = some cols) (hrep : repairFamily s i j = [])
    (v : List Nat) (p : Nat) (hok : refineOk s v p = true) :
    sepP (refineCols cols v p) i j = false := by
  have hacc : v ∈ cols ∧ p < s.occ.length := by
    have h := hok
    unfold refineOk at h
    rw [hcols] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2⟩
  have hv := hacc.1
  have hp := hacc.2
  cases hsep : sepP (refineCols cols v p) i j with
  | false => rfl
  | true =>
      have hmem : (v, p) ∈ repairFamily s i j := by
        unfold repairFamily
        apply List.mem_filter.mpr
        refine ⟨menu_complete s cols hcols v p hv hp, ?_⟩
        simp only [hcols, hok, hsep]
        rfl
      rw [hrep] at hmem
      cases hmem

/-- The two-rule: at an obstructed pair with distinct endpoints and the first in bounds,
either some same-level repair exists, or every accepted same-level refinement fails to
separate the pair (`repair_exhausted`) and the singleton column on `i` is an extension
proposal (`extension_always_available`). -/
theorem two_rule (s : PState) (i j : Nat)
    (hobst : obstP s i j = true) (hij : i ≠ j) (hi : i < s.occ.length) :
    repairFamily s i j ≠ [] ∨
      ((∀ cols, s.obs = some cols → ∀ v p,
          refineOk s v p = true → sepP (refineCols cols v p) i j = false) ∧
        [i] ∈ extensionProposals s i j) := by
  cases hrep : repairFamily s i j with
  | cons m rest => exact Or.inl (fun hc => nomatch hc)
  | nil =>
      exact Or.inr ⟨fun cols hcols v p hok => repair_exhausted s i j cols hcols hrep v p hok,
        extension_always_available s i j hobst hij hi⟩

/-- Proposal is not execution: an unlicensed state accepts no new column. -/
theorem proposal_not_execution (s : PState) (c : List Nat)
    (h : s.licensed = false) : step s (.addCol c) = s := by
  cases hh : s.halted <;> simp [step, hh, h]

/-- An empty budget blocks a new column the same way. -/
theorem budget_gates_execution (s : PState) (c : List Nat)
    (h : s.budget = 0) : step s (.addCol c) = s := by
  cases hh : s.halted <;> simp [step, hh, h]

/-! ## Refusal and the terminal -/

theorem refusal_object_inert (s : PState) (i j : Nat) :
    (step s (.refuse i j)).occ = s.occ ∧ (step s (.refuse i j)).wit = s.wit ∧
      (step s (.refuse i j)).prot = s.prot ∧ (step s (.refuse i j)).obs = s.obs ∧
      (step s (.refuse i j)).budget = s.budget := by
  simp only [step]
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem refusal_not_terminal (s : PState) (i j : Nat) :
    (step s (.refuse i j)).halted = s.halted := by
  simp only [step]
  repeat' split
  all_goals rfl

theorem step_halted (t : PState) (e : PEvent) (h : t.halted = true) : step t e = t := by
  cases t with
  | mk occ asserted wit prot obs budget licensed refusals halted =>
      dsimp only at h
      subst h
      cases e <;> rfl

theorem terminal_absorbing (s : PState) (e : PEvent) :
    step (step s .halt) e = step s .halt :=
  step_halted _ _ rfl

/-! ## Re-evaluation -/

/-- An executed accepted column that separates the pair removes its obstruction. -/
theorem extension_resolves (s : PState) (c : List Nat) (i j : Nat)
    (hok : colOk s c = true) (hsep : sepCol c i j = true)
    (hlic : s.licensed = true) (hbud : 0 < s.budget) (hh : s.halted = false) :
    obstP (step s (.addCol c)) i j = false := by
  cases hcols : s.obs with
  | none =>
      unfold colOk at hok
      rw [hcols] at hok
      cases hok
  | some cols =>
      have hguard : (colOk s c && s.licensed && decide (0 < s.budget)) = true := by
        rw [hok, hlic, decide_eq_true hbud]; rfl
      have hstep : step s (.addCol c) =
          { s with obs := some (cols ++ [c]), budget := s.budget - 1 } := by
        simp only [step, hh, hguard, hcols]
        rfl
      rw [hstep, obst_agrees_when_declared _ (cols ++ [c]) rfl i j]
      have hnew : zeroP (cols ++ [c]) i j = false := by
        unfold zeroP sepP
        rw [List.any_eq_true.mpr ⟨c, List.mem_append_right _ (List.mem_singleton_self c), hsep⟩]
        rfl
      rw [hnew]
      simp

/-! ## The next-event family -/

def obstructedPairs (s : PState) : List (Nat × Nat) := s.prot.filter (fun r => obstP s r.1 r.2)

/-- Proposal menu, not an enabled/executable menu: repair blocks for every
same-level repair, funded extension blocks for every proposal. Membership
does not imply `enabledP` after funding (`unlicensed_fixture`) or a
positive budget; enabledness is `enabledP` and execution is `step`/`replayP`. -/
def nextFamilyP (s : PState) : List (List PEvent) :=
  (obstructedPairs s).flatMap fun r =>
    (repairFamily s r.1 r.2).map (fun m => [PEvent.refineCol m.1 m.2])
      ++ (extensionProposals s r.1 r.2).map (fun c => [PEvent.setBudget 1, PEvent.addCol c])

/-- With no obstructed protected pair the family is empty. -/
theorem nextFamilyP_stop (s : PState) (hq : ∀ r ∈ s.prot, obstP s r.1 r.2 = false) :
    nextFamilyP s = [] := by
  have hgen : ∀ l : List (Nat × Nat), (∀ r ∈ l, obstP s r.1 r.2 = false) →
      l.filter (fun r => obstP s r.1 r.2) = [] := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons r rest ih =>
        intro hl
        rw [List.filter_cons, hl r List.mem_cons_self]
        exact ih (fun x hx => hl x (List.mem_cons_of_mem r hx))
  have hf : obstructedPairs s = [] := hgen s.prot hq
  unfold nextFamilyP
  rw [hf]
  rfl

theorem obstructed_mem (s : PState) (i j : Nat) (hobst : obstP s i j = true) :
    (i, j) ∈ obstructedPairs s :=
  List.mem_filter.mpr ⟨of_decide_eq_true (gates_of_obst s i j hobst).2.1, hobst⟩

theorem nextFamilyP_nonempty (s : PState) (i j : Nat)
    (hobst : obstP s i j = true) (hij : i ≠ j) (hi : i < s.occ.length) :
    [PEvent.setBudget 1, PEvent.addCol [i]] ∈ nextFamilyP s :=
  List.mem_flatMap.mpr ⟨(i, j), obstructed_mem s i j hobst,
    List.mem_append_right _
      (List.mem_map.mpr ⟨[i], extension_always_available s i j hobst hij hi, rfl⟩)⟩

theorem nextFamilyP_complete_repair (s : PState) (i j : Nat) (m : List Nat × Nat)
    (hobst : obstP s i j = true) (hm : m ∈ repairFamily s i j) :
    [PEvent.refineCol m.1 m.2] ∈ nextFamilyP s :=
  List.mem_flatMap.mpr ⟨(i, j), obstructed_mem s i j hobst,
    List.mem_append_left _ (List.mem_map.mpr ⟨m, hm, rfl⟩)⟩

theorem nextFamilyP_complete_ext (s : PState) (i j : Nat) (c : List Nat)
    (hobst : obstP s i j = true) (hc : c ∈ extensionProposals s i j) :
    [PEvent.setBudget 1, PEvent.addCol c] ∈ nextFamilyP s :=
  List.mem_flatMap.mpr ⟨(i, j), obstructed_mem s i j hobst,
    List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩

/-! ## Twin fixtures (PFP parity test) -/

/-- Three positions, two retained and protected pairs, one declared column `[0]`. -/
def refineFixture : PState :=
  { occ := [0, 1, 2], asserted := [(0, 1), (1, 2)], wit := [(0, 1), (1, 2)],
    prot := [(0, 1), (1, 2)], obs := some [[0]], budget := 1, licensed := false,
    refusals := [], halted := false }

/-- Refining `[0]` by `1` would lose the separation of `(0, 1)`; refining by `2` is accepted,
spends the budget, needs no extension license, and refusal of the obstructed `(1, 2)` is
recorded although a repair is available. -/
theorem refine_fixture :
    refineOk refineFixture [0] 1 = false ∧ refineOk refineFixture [0] 2 = true ∧
      (step refineFixture (.refineCol [0] 2)).obs = some [[2, 0]] ∧
      (step refineFixture (.refineCol [0] 2)).budget = 0 ∧
      obstP refineFixture 1 2 = true ∧
      (step refineFixture (.refuse 1 2)).refusals = [(1, 2)] := by
  decide

/-- An unlicensed obstructed state: two funded extension blocks, each still disabled after
funding. -/
def unlicensedFixture : PState :=
  { occ := [0, 1], asserted := [], wit := [(0, 1)], prot := [(0, 1)], obs := some [],
    budget := 0, licensed := false, refusals := [], halted := false }

theorem unlicensed_fixture :
    nextFamilyP unlicensedFixture =
        [[.setBudget 1, .addCol [0]], [.setBudget 1, .addCol [1]]] ∧
      enabledP (step unlicensedFixture (.setBudget 1)) (.addCol [0]) = false ∧
      enabledP (step unlicensedFixture (.setBudget 1)) (.addCol [1]) = false := by
  decide

end WitnessedDifference.PrimitivePassage
