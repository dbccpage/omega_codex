---
id: "DER-138"
code: "L57-SEPARATION-NEEDS-MENTIONING-INSTANCE"
title: "Separation Needs a Mentioning Instance: Collapsed Pairs Stay Collapsed Under Non-Instance Events on Well-Formed RungRegimes"
stage: "06_wdp"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
uuid: "c3b3e5d0-7b45-5d7c-b035-80ddf358d3ec"
spine_rung: "2"
dag_layer: "6_WDP_CANONICAL_REPLAY_AND_BRIDGE"
parents:
  - "DER-106"
  - "DER-73"
  - "OWE-01"
  - "OWE-04"
children: []
ledger_rows:
  - "N12"
  - "N30"
  - "N32"
lean_module: "WitnessedDifference.SeparationNeedsMention"
lean_file: "fm/lean/WitnessedDifference/SeparationNeedsMention.lean"
receipt: "dag/derivations/06_wdp/evidence/lean_receipts/wdp_separation_needs_mention_verification.json"
lean_theorems:
  - "mem_plug_of_hole"
  - "derivable_inst_unmentioned"
  - "separable_inst_unmentioned"
  - "collapsed_inst_unmentioned"
  - "slots_ok_of_plug_mem"
  - "collapsed_step_keep"
  - "separable_step_keep"
  - "replay_cons"
  - "separation_needs_mention"
  - "collapse_needs_mention_or_rule"
  - "moved_pairs_meet_mentions"
  - "one_inst_moves_two_pairs"
  - "response_collapses_a_pair"
  - "separation_instance"
  - "getD_lt"
  - "separation_needs_wf"
  - "collapse_needs_rule"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_separation_needs_mention_mutations.rs"
  - "code/rust/tests/spine/distinction.rs"
rust_oracle: "code/rust/math/information_theory/distinction.rs"
test_tiers:
  unit: "code/rust/tests/spine/distinction.rs"
  integration: "code/rust/tests/spine/distinction.rs"
  e2e: "code/rust/tests/spine/distinction.rs"
  mutation: "code/rust/checks/checks_g09/tests/test_separation_needs_mention_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-138: Separation Needs a Mentioning Instance: Collapsed Pairs Stay Collapsed Under Non-Instance Events on Well-Formed RungRegimes

## §1. Mathematical Statement

### 1.1 Scope, source and layer

Node `DER-138` (`L57-SEPARATION-NEEDS-MENTIONING-INSTANCE`), bucket `DERIVED`, status `LEAN4_AND_PYTHON_VERIFIED`, DAG layer `6_WDP_CANONICAL_REPLAY_AND_BRIDGE`. In `../08_spine/codex_spine.md` it is a derived node of rung 2 (Distinction).

- **Layer of the claim**: structural obstruction on histories (the layer named in the DAG statement). It constructs no history; it is not an operational specification and records no performed witnessing.
- **Source**: Core-only reconstruction of `19L57G1@217130a:research/second_response/lean/SecondResponse/Move.lean`. The module imports `WitnessedDifference.RungIso` (DER-106) and through it the `RungRegime` carrier of `WdpBatch9`.

### 1.2 Statement as registered in the DAG

The statement field of the node in `dag/derivation_dag.json`, verbatim:

> In fm/lean/WitnessedDifference/SeparationNeedsMention.lean (core-only reconstruction of 19L57G1@217130a:research/second_response/lean/SecondResponse/Move.lean; layer structural obstruction): on WdpBatch9.RungRegime with RungIso.wf, separable and collapsed, a pair of data moves between collapsed and separable only through events that mention it. States: adding an instance whose arguments miss the plugged datum leaves derivability unchanged, so an accepted instance admission mentioning neither datum of a pair leaves its separability and collapse unchanged, with no wf hypothesis (derivable_inst_unmentioned, separable_inst_unmentioned, collapsed_inst_unmentioned); on a wf regime every accepted event that is not an instance admission keeps a collapsed pair collapsed (collapsed_step_keep, with slots_ok_of_plug_mem), and with no wf hypothesis every accepted event that is neither an instance nor a rule admission keeps a separable pair separable (separable_step_keep); main result: from a wf base, every history accepted by replayRung that turns a collapsed pair d, d' into a separable one contains admitInst f args with d or d' among args (separation_needs_mention, using replay_cons and RungIso.wf_step); the reverse, with no hypothesis on the base, an accepted history turning a separable pair into a collapsed one contains such a mentioning instance or a rule admission (collapse_needs_mention_or_rule); for a wf base and a history without rule admission either move needs a mentioning instance (moved_pairs_meet_mentions). Countermodels: one admitInst on a wf regime with three data separates two collapsed pairs at once (one_inst_moves_two_pairs); another separates one collapsed pair and collapses a separable pair (response_collapses_a_pair). Fixture applying the main result: separation_instance. Negative fixtures: separation_needs_wf (a base that is not wf, a pair collapsed on it, the history [admitDatum] with no instance admission, pair separable afterwards, so wf cannot be dropped); collapse_needs_rule (one rule admission collapses a separable pair with no instance admission, so the rule clause cannot be dropped). This is a structural obstruction on histories; it does not price OWE-07 (operational witness acquisition) and constructs no history. Existing one-step analogue in the atlas: Derivation/Mention.lean collapsed_append_unmentioning. No minima. Admissions without a catalog key, named in the module: chosen carrier RungRegime, chosen readout derivableRung at plugged contexts, DecidableEq via insertNew, wf of the base as hypothesis, the history supplied. Differences from the source: step_wf is cited as RungIso.wf_step, not restated; collapsed_inst_unmentioned is derived from the separable version; separation_needs_inst is not carried; Omega's wf also asks ordered requirements and arity at least one, unused here. OPEN/OWED: how a mentioning instance is obtained (OWE-07) is not addressed.

### 1.3 What is supplied

Admissions named on the node and the owed node that provides each (admissions catalog of the DAG):

- `S0_lean_core_host`, provided by `OWE-01` (Constructive Type-Theoretic Host Substrate (S0)).
- `M2_indexed_context_family`, provided by `OWE-04` (Post-Seal Unfreezing Mechanisms: Multiplicity, Indexed Family, or Dynamics (M1-M3)).
- `M3_step_history_dynamics`, provided by `OWE-04` (Post-Seal Unfreezing Mechanisms: Multiplicity, Indexed Family, or Dynamics (M1-M3)).

Supplied in the statements themselves, without a catalog key:

- The chosen carrier `RungRegime` (data count, form arities, instances, rules, requirements) and its events `RungEvent` (`supply`, `admitDatum`, `admitForm`, `admitInst`, `admitRuleAll`, `impose`).
- The chosen readout `derivableRung r i := i ∈ r.insts ∨ i.1 ∈ r.rules` at plugged contexts.
- `DecidableEq` through `insertNew`.
- `wf` of the base regime, as a hypothesis where written.
- The history itself: every statement is about a supplied list of events accepted by `replayRung`.

### 1.4 Definitions

- `stepRung r e` applies one event and refuses a malformed one; `replayRung h base` folds `stepRung` over the history `h`.
- `separable r d d'`: some well-formed context reads `d` and `d'` differently under `derivableRung`. `collapsed r d d'`: every well-formed context reads them alike. (`RungIso.collapsed_iff_not_separable` relates the two.)
- `RungIso.wf r`: instances name declared forms with matching arity and admitted data, rules name declared forms, requirements are ordered and admitted, arities are at least one.
- A history *contains a mentioning instance* for `d`, `d'` when `∃ f args, admitInst f args ∈ h ∧ (d ∈ args ∨ d' ∈ args)`.

### 1.5 Results

1. **Unmentioned instances change nothing.** Adding an instance whose arguments miss the plugged datum leaves derivability at that context unchanged (`derivable_inst_unmentioned`, with `mem_plug_of_hole`). So an accepted instance admission mentioning neither datum of a pair leaves its separability and its collapse unchanged, with no `wf` hypothesis (`separable_inst_unmentioned`, `collapsed_inst_unmentioned`).
2. **One step.** On a `wf` regime every accepted event that is not an instance admission keeps a collapsed pair collapsed (`collapsed_step_keep`, with `slots_ok_of_plug_mem`). With no `wf` hypothesis every accepted event that is neither an instance nor a rule admission keeps a separable pair separable (`separable_step_keep`).
3. **Main result.** From a `wf` base, every history accepted by `replayRung` that turns a collapsed pair `d`, `d'` into a separable one contains `admitInst f args` with `d` or `d'` among `args` (`separation_needs_mention`, using `replay_cons` and `RungIso.wf_step`).
4. **The reverse move.** With no hypothesis on the base, an accepted history that turns a separable pair into a collapsed one contains a mentioning instance or a rule admission (`collapse_needs_mention_or_rule`).
5. **Both moves.** For a `wf` base and a history without rule admission, either move needs a mentioning instance (`moved_pairs_meet_mentions`).
6. **Countermodels to stronger readings.** One `admitInst` on a `wf` regime with three data separates two collapsed pairs at once (`one_inst_moves_two_pairs`); another separates one collapsed pair and collapses a separable pair (`response_collapses_a_pair`). `separation_instance` applies the main result to a one-event history.

### 1.6 What is forced and what is admitted

**Forced, given the admissions.** Given the carrier, the readout and a `wf` base: a pair of data moves from collapsed to separable only through an instance admission that mentions it. This is an obstruction on which histories can produce a separation; it holds for every accepted history and is not a statement about any particular one.

**Admitted.** The carrier and readout, decidable equality, `wf` of the base, and the history. The DAG also records the catalog admissions M2 (indexed context family) and M3 (step and history dynamics), both under OWE-04.

### 1.7 What this node does not show

- **OPEN/OWED:** how a mentioning instance is obtained is not addressed. The node does not price OWE-07 (operational witness acquisition) and constructs no history.
- No minimum is stated: there is no bound on the number of events, and item 6 shows one instance can move several pairs.
- Differences from the source, as the DAG statement lists: `step_wf` is cited as `RungIso.wf_step` and not restated; `collapsed_inst_unmentioned` is derived from the separable version; `separation_needs_inst` is not carried; this repository's `wf` also asks ordered requirements and arity at least one, which are unused here.
- An existing one-step analogue elsewhere in the atlas is `Derivation/Mention.lean` `collapsed_append_unmentioning`; it is not imported.

## §2. Formal Proof Correspondence

### 2.1 Module and receipt

- **Module**: `WitnessedDifference.SeparationNeedsMention`, file `fm/lean/WitnessedDifference/SeparationNeedsMention.lean`.
- **Imports**: `WitnessedDifference.RungIso`. No Mathlib.
- **Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_separation_needs_mention_verification.json`, `verified: true`, toolchain `leanprover/lean4:v4.33.0`.
- **Source hash in the receipt**: `4b5259143565b5d64e8a1772aac0a13b2d9e724b22b0b5f6bdf58db5c513ab18` (equal to the SHA-256 of the file when this paper was written).
- **Theorems**: the receipt checks 17 theorems of the module; 17 are bound to this node in the DAG.

### 2.2 Main statements, quoted from the Lean source

The statements below are copied from the module, up to the `:=` that begins each proof.

```lean
theorem separable_inst_unmentioned {r r' : RungRegime} {f : Nat} {args : List Nat}
    {d d' : Nat} (h : stepRung r (.admitInst f args) = some r') (hd : d ∉ args)
    (hd' : d' ∉ args) : separable r' d d' ↔ separable r d d'

theorem collapsed_step_keep {r r' : RungRegime} {e : RungEvent} {d d' : Nat}
    (hwf : wf r) (hi : ∀ f args, e ≠ .admitInst f args)
    (h : stepRung r e = some r') (hc : collapsed r d d') : collapsed r' d d'

theorem separable_step_keep {r r' : RungRegime} {e : RungEvent} {d d' : Nat}
    (hi : ∀ f args, e ≠ .admitInst f args) (hr : ∀ g, e ≠ .admitRuleAll g)
    (h : stepRung r e = some r') (hs : separable r d d') : separable r' d d'

theorem separation_needs_mention (h : List RungEvent) :
    ∀ {r r' : RungRegime} {d d' : Nat}, wf r → replayRung h r = some r' →
      collapsed r d d' → separable r' d d' →
      ∃ f args, RungEvent.admitInst f args ∈ h ∧ (d ∈ args ∨ d' ∈ args)

theorem collapse_needs_mention_or_rule (h : List RungEvent) :
    ∀ {r r' : RungRegime} {d d' : Nat}, replayRung h r = some r' →
      separable r d d' → collapsed r' d d' →
      (∃ f args, RungEvent.admitInst f args ∈ h ∧ (d ∈ args ∨ d' ∈ args)) ∨
        ∃ g, RungEvent.admitRuleAll g ∈ h

theorem moved_pairs_meet_mentions {h : List RungEvent} {r r' : RungRegime} {d d' : Nat}
    (hwf : wf r) (hrep : replayRung h r = some r')
    (hr : ∀ g, RungEvent.admitRuleAll g ∉ h)
    (hmove : (collapsed r d d' ∧ separable r' d d') ∨
      (separable r d d' ∧ collapsed r' d d')) :
    ∃ f args, RungEvent.admitInst f args ∈ h ∧ (d ∈ args ∨ d' ∈ args)

theorem separation_needs_wf :
    ¬ wf strayBase ∧ collapsed strayBase 0 1 ∧
      replayRung [RungEvent.admitDatum] strayBase = some strayAfter ∧
      separable strayAfter 0 1 ∧ ∀ f args, RungEvent.admitInst f args ∉ [RungEvent.admitDatum]

theorem collapse_needs_rule :
    separable ⟨2, [1], [(0, [0])], [], []⟩ 0 1 ∧
      replayRung [RungEvent.admitRuleAll 0] ⟨2, [1], [(0, [0])], [], []⟩ =
        some ⟨2, [1], [(0, [0])], [0], []⟩ ∧
      collapsed ⟨2, [1], [(0, [0])], [0], []⟩ 0 1 ∧
      ∀ f args, RungEvent.admitInst f args ∉ [RungEvent.admitRuleAll 0]
```

### 2.3 Axiom dependencies as recorded in the receipt

Allowed axioms for the module in the receipt: `Quot.sound`, `propext`. The receipt lists, for each theorem, the axioms its proof term depends on. No theorem bound to this node depends on `Classical.choice` or `sorryAx`.

- **No axioms** (1): `getD_lt`
- **`Quot.sound`, `propext`** (14): `mem_plug_of_hole`, `derivable_inst_unmentioned`, `separable_inst_unmentioned`, `collapsed_inst_unmentioned`, `slots_ok_of_plug_mem`, `collapsed_step_keep`, `separation_needs_mention`, `collapse_needs_mention_or_rule`, `moved_pairs_meet_mentions`, `one_inst_moves_two_pairs`, `response_collapses_a_pair`, `separation_instance`, `separation_needs_wf`, `collapse_needs_rule`
- **`propext`** (2): `separable_step_keep`, `replay_cons`

## §3. Computational Complexity / Mechanics

### 3.1 Checks bound to this node in the DAG

- `scripts/check_primitive_difference.py`: builds the scoped Lean module with the pinned toolchain and records every theorem's axiom dependencies; it produces the receipt of §2.
- `tests/test_separation_needs_mention_mutations.py`: statement mutations of the Lean module; each mutant must fail to compile. Gated by `OMEGA_TEST_LEAN_MUTATIONS=1`.

The Python checks use the standard library only. The Lean statements are checked by the Lean kernel; the finite computations, where present, are exhaustive over the finite sets they state, in exact integer or Boolean arithmetic.

### 3.2 Harness fields of the front matter

`scripts/audit_wdp_derivation_papers.py` requires every paper in this directory to name a `python_oracle` under `code/python/` and four `test_tiers`. The fields above name the shared harness that sibling papers of this stage use (`code/python/src/wdp/chapters/ch22_synthesis_calculus.py` and its tiers). That harness does not compute any statement of this node: a search of `code/` for the module name `SeparationNeedsMention` finds nothing. The checks that bear on this node are those of 3.1 and the receipt of §2.

## §4. Falsification Criteria / Negative Controls

### 4.1 Falsification boundary

The receipt records the SHA-256 of the source file, the toolchain and the axioms of each theorem. The node's Lean claim fails if a bound theorem is removed or renamed, if its statement no longer compiles, or if it acquires an axiom outside `Quot.sound`, `propext`. A statement mutation that still compiles means the theorem did not carry the content this paper attributes to it. Passing checks support the statements of §1.5 in the declared setting and nothing in §1.7.

### 4.2 Negative controls and countermodels

- `separation_needs_wf`: a base that is not `wf`, a pair collapsed on it, the history `[admitDatum]` with no instance admission, and the pair separable afterwards. So `wf` cannot be dropped from the main result. (`getD_lt` is a helper of this fixture.)
- `collapse_needs_rule`: one rule admission collapses a separable pair with no instance admission. So the rule clause of item 4 cannot be dropped.
- `one_inst_moves_two_pairs` and `response_collapses_a_pair` are controls against reading the result as one pair per instance, or as monotone.
- Statement mutations: `tests/test_separation_needs_mention_mutations.py`; each mutant must fail to compile.

### 4.3 DAG edges

Parents (edges into this node):

- `DER-106` (derives; DERIVED): RungRegime Isomorphism with Rules and Sorted Requirements: Component Counts on Clean Regimes, Separability, Demand and Exhaustion Transport, and Matched-History First Counts. Imports RungIso: wf, wfCtx, separable, collapsed, collapsed_iff_not_separable, wf_step, step_cases, mem_insertNew, getD_append_lt, ctx_of_single_unary.
- `DER-73` (extends_to; DERIVED): WDP Batch 11 Synthesis: Succession Counts, Duration Readings, Element Count Across Component-Count Isomorphism, Two-Ness, and Exhaustion. Sits beside the WdpBatch11 history readings (through RungIso); adds which events can move a pair between collapsed and separable.
- `OWE-01` (requires_admission; OWED): Constructive Type-Theoretic Host Substrate (S0). Lean 4.33 core is the host logic.
- `OWE-04` (requires_admission; OWED): Post-Seal Unfreezing Mechanisms: Multiplicity, Indexed Family, or Dynamics (M1-M3). separable and collapsed quantify over the well-formed contexts of a regime. stepRung and replayRung index regimes by event histories.

Children (edges out of this node):

- None. The node is a leaf of the DAG at the time of writing.
