# Recommended Operad System for Omega Engine, Woland, and Symbol Game

**Status:** proposal, derived from the evidence in
[operad_consolidation_synthesis.md](operad_consolidation_synthesis.md).
Every design choice below is tagged with the evidence that drove it.
Anything not so tagged is an open decision, listed at the end.
**AuthorityEffect: None** for the system itself: the system records and
checks; it never mints authority.

## The recommendation in one paragraph

Adopt **one shared core: a coloured, planar (non-symmetric) multicategory
with partial typed substitution, five-field port identity, fail-closed
typed refusals, and receipt-bound replay** — the structure the corpus
already implements in fragments and names correctly in
`skill_operad/_docs/OWNERSHIP.md` @ `be71ab77`. Do **not** adopt a symmetric
operad (no equivariance exists in practice), do **not** adopt the empty
`composition_matrix.json` as a composition engine (it records no
compositions), and do **not** promote the destination
`omega_operads_contracts.py` to a checker (it validates record identity
only). Omega Engine, Woland, and Symbol Game share the core; each keeps its
own colour extension, guard set, and routing rules in its own layer
(§Project layers). The Lean fragments (SymbolGame `DemandRewrite`,
OmegaEngine `forge/sieve/Receipt`, PFP `Section`) are the core's reference
semantics: where a Python/Rust surface and a Lean theorem disagree, the
theorem governs and the surface is repaired.

## Why this design over the alternatives

| Candidate | Compositional correctness | Guard/obligation enforcement | Traceability | Ease of use | Migration cost | Verdict |
|---|---|---|---|---|---|---|
| **A. Coloured planar multicategory core (recommended)** | Matches the implemented substitution exactly (`SEMANTICS_MAP` §4); Lean `DemandRewrite.compose` + mismatched-middle obstruction is the same shape | Five-field port check + typed refusals already mutation-tested (OEWAS-002/006) | Receipt-bound replay already the house discipline | One vocabulary for all three projects | Lowest: names what exists | **Adopt** |
| B. Full symmetric operad | Requires equivariance laws nothing implements; signature flags `equivariant: true` on identities only, stale per dictionary | No additional guard evidence | No gain | Heavier | High, buys no checked behaviour | Retire as a claim; keep as mathematics vocabulary |
| C. Registry/graph only (operations list + workflow graph validation) | Graph port validates workflows but has no substitution law; slot-shift defect was caught by a substitution test, not the graph | Good for workflows, silent on composition | Good | Easy | Low | Merge into A as the workflow layer, not the core |
| D. Skill-garden refoundation (higher/∞-operad, univalent minting) | Proposal only; no implementation, no laws checked | None | None | — | Highest | Retire from the design; survives only as Walk Basin 11–12 research questions |

## The shared core (smallest that earns its place)

### Colours

A colour is a governed identifier with an inhabitant obligation: a colour
exists only if a registered operation or operand inhabits it (corpus rule,
`SEMANTICS_MAP` §1). Core colour set, union of the historical 10 and the
Lean sorts, each owned by one project layer:

- Historical skill colours: State, Proof, Paper, Code, Contract, Receipt,
  Ledger, Diagram, Audit, Post.
- Symbol Game sorts: Glyph, Inscription, Demand, Report, Result (from
  `SymbolGame` / `PFP.Rewriting`: `Letter`, `Input`, `Span`, `Entry`,
  `Packet` map onto Inscription/Paper/Receipt — mapping table in the
  synthesis; `Open`/`Closed` are **retired as colours** and become a
  two-valued *status axis* on operands, fixing the drift flagged in
  `05_operands.yaml`).
- Omega Engine sorts: V3 (vertex data), E3 (edge data), EdgeData, Potential,
  Candidate, Verdict, TraceEvent.

Colours from different layers are never identified by name alone
(dictionary rule). A bridge between layers is an explicit operation with
its own receipt.

### Operation record (the one schema)

```text
Operation {
  op_id:        stable URN (urn:omega:operad:<layer>:<name>:v<k>)
  owner:        project layer + component
  version:      integer, monotone
  inputs:       ordered list of Port        // arity = len(inputs)
  output:       Port
  guard:        optional named guard op (itself an Operation, colour → Audit or Receipt)
  effects:      list of effect tags (provider-call, state-write, none, …)
  obligations:  list of open-obligation templates emitted on execution
  evidence:     required receipt kind (kernel | executable-check | observed | none)
  residual:     unknown | exact | contractive   // contractive only with an independent certificate path
  status:       candidate | typed | bound | tested | admitted
}
Port {
  colour, schema_ref, schema_digest, validator_ref, validator_digest   // the five fields
}
```

This is the corpus's own shape, unified: `operad_signature.json` supplies
identity/signature, `typed_workflow_v1.md` supplies the five-field port,
`catalog/contracts/v1/typed_capability.schema.json` supplies the wire
discipline (every kind hard-codes `admission: "Unadmitted"`,
`authority_effect: "None"` — adopted verbatim as core invariants).

### Composition

- **Slot substitution** `B ∘ᵢ A` (0-based) is the only core composition.
  Admissible iff A's output port agrees with B's slot-i port on **all five
  fields**, both operations are non-retired, and the composite's guard set
  (union, with slot-shifted indices) is satisfiable. Result inputs are the
  splice `B.inputs[:i] + A.inputs + B.inputs[i+1:]`; output is B's output.
- **Units:** `identity_c : (c) → c` for every colour c. Unit *laws* are
  per-layer obligations, not core claims (dictionary: existence and laws
  are separate claims; Lean `Section.cancel` proves the law for the
  rewriting layer's sections specifically).
- **Associativity:** core *requires* the nested/disjoint substitution
  identities as the admission test for any operation family claiming
  `tested` status, with the slot-shift law
  `(θ∘ᵢφ)∘ᵢ₊ⱼψ = θ∘ᵢ(φ∘ⱼψ)` checked on a supported triple. Currently
  **no family passes** (composition matrix empty; prior witness deleted).
  This is the core's largest open obligation (Walk Q7–Q8).
- **Planar only.** No permutation action. A routing permutation is data
  for the router, never an operad symmetry (dictionary rule, adopted).
- **Refusals are values,** typed: `IllTypedCompositionRefusal`,
  `MissingColourRefusal`, `NonMonotoneResidualRefusal` (core set, from
  `SEMANTICS_MAP` §4), plus per-layer codes (workflow refusal codes in the
  synthesis §Workflow; `BAD_STEP` from the strict-typed-input operand;
  `SHARED_OUTPUT_UNSUPPORTED` for fanout in the typed subset).

### From declaration to execution

1. Declaration (JSON, schema-governed; YAML is a view, never a second
   source — resolves the YAML/JSON twin drift by rule).
2. Compilation to a candidate plan: exact port matching, each external
   input consumed exactly once, no copying/dropping/permutation/feedback/
   sharing in the typed subset. Compilation executes nothing.
3. Terms check: candidate is Unadmitted with `AuthorityEffect: None`
   until a human-signed admission (the `governance/instruction_admission`
   v0.1 mechanism) binds it. Digests are **recomputed at admission**
   (source-contract bug, synthesis §Counterexamples).
4. Execution through the native graph port; the whole native validity
   result is checked, not a stage list.
5. Receipt: `{plan, workflow_digest, occurrence_order, native_report,
   checker_identity, checker_version, source_pins}` with explicit
   `not_attested` fields where a binding was not established. Replay is
   offline and byte-bound. A receipt never grants standing
   (`receipt_without_grant_has_no_standing`, OmegaEngine Lean).

### Validation and receipt behaviour

- Evidence classes are four, disjoint, and printed on every receipt:
  **kernel-checked** (Lean theorem on the exact statement),
  **executable-check** (a named checker ran on the exact payload, with
  mutation controls), **observed** (run records, agreement rates),
  **supplied** (caller-asserted; never promotes). The destination
  contracts file's records are class *supplied* with an identity check —
  its ceiling stays `LocalReplay` and it is retained as custody, not used
  as a checker.
- Every guard that can refuse must ship with a mutation control: remove
  the guard, the suite goes RED, restore, green, all three states
  SHA-pinned (the OEWAS-002/003/006 pattern, adopted as core policy).
- Costs are exact: budgets in micro-USD integers in records; any future
  exact check uses integers/rationals only.

#### Empirical workflow skeletons (from `docs/operads_workflows/`)

The 20-folder workflow review (full census, skeletons, and fences in
[`operads_workflows_skeleton_digest.md`](operads_workflows_skeleton_digest.md))
found two broad process families actually run (not an exhaustive
execution semantics — direct arms, multi-call self-critique,
pre-dispatch refusal and deterministic-replay arms all occur as
variants), and this specification adopts both as the empirical
reference for the receipt behaviour above:

- **Track A — Pilot / Host-Checked Loop** (`observed`): `request ->
  response -> host_check (matrix / charpoly / artifact validation) ->
  sqlite ledger -> run.json + run.sha256`. The terminal status is a
  typed outcome — `completed`, `certificate_refused`,
  `representation_refused`, `admission_failure`,
  `artifact_validation_failure` — and a refusal is a recorded, hashed
  run, never an absence and never a completion (the pre-dispatch
  `admission_failure` run is the one observed exception to the ledger
  stage: no call was dispatched, so it has no call ledger). Checked and ungated
  arms run side by side as controls. All 23 Track A `run.json` records
  carry `accuracy_status: unscored_no_evaluator_feedback`.
- **Track B — Mutation-Gated Contract Loop** (`observed` / finite
  check): `Red -> Minimal Green -> Guard / Mutation Kill -> Restored
  Green -> Final Green`, every stage a named, SHA-pinned log, and every
  mutation record closing with the original bytes restored.

The guards with a recorded mutation kill in those run sets — the
concrete list behind the "every guard must ship with a mutation
control" rule above — are: `nonzero_slot_shift`, `inventory_type_guard`,
`step_guard`, `unguarded_operation_lookup`, `body_byte_binding_guard`,
`external_digest_guard`, `nested_colour_key_equality`,
`array_recursion`, `duplicate_guard`, `single_hit_bound`,
`task_subject_guard` (plus `object_recursion`, `persona_detection`,
`raw_digest`, `schema_digest`, `executor_digest`,
`wire_unknown_field_guard`, `suppress_actual_finding`, and the
typed-workflow entry-boundary / negative-verdict / source-pin
controls). A guard claiming mutation-tested status must have a corresponding
  recorded kill; guard validity can also rest on other evidence
  classes (proof, exhaustive finite check, independent comparison). These are
observed run records and finite checks on the recorded bytes; they do
not establish general operad soundness.

## Project layers (where different rules belong)

**Omega Engine layer.** Colours V3/E3/EdgeData/Potential/Candidate/Verdict.
Operations: `forge` (Terms × List Potential → List Candidate), `sieve`
(Terms × Candidate → Verdict, guard = measured defect vs tolerance,
exact-integer), `observeReplay`. Governing theorems: `curl_d0`,
`exact_iff_curl_zero`, `min_residual_eq_abs_curl` — the obstruction (curl)
is the minimal residual, so the layer's residual policy is *exact*, the
only layer allowed `residual: exact` today. Receipt = the Lean `Receipt`
Prop shape; replay ⇔ receipt is this layer's admission test for any new
operation.

**Woland layer.** Colours: the historical 10 + seat colours. Operations are
seat actions with the standing routing law: Hella receives every prompt
first and decides work/ignore; Begemot constructs exactly three
candidates; Koroviev opposes in detail; Woland adjudicates routing to the
Master/review. (Councils, where they appear, are Procurator / First
Curator / Second Curator / Secretary.) Stage ordering follows
`OmegaEngine.PFP` StageSpec prerequisite theorems. Woland owns attempts,
budget, and route scores; the claim-hygiene direct-vs-composed route pair
is the layer's reference routing decision. Anti-skills and antibodies are
guard operations in this layer (`woland-scope-falsifier` predicate
`ALL(NOT_SUBSET_FIELDS(claim_scope, evidence_scope))`, trigger PRE_SEAL,
enforcement FINDING, `runtime_enforcement: false`, status PROPOSED — kept
exactly that honest until a runtime binds it).

**Symbol Game layer.** Colours Glyph/Inscription/Demand/Report/Result.
Operations: `parse`/`render` (38-glyph wire, roundtrip kernel-checked),
`DemandRewrite.compose` (guard = middle-type agreement, obstruction is a
theorem), `LiftForget` lift/forget pair (`old_image_law` is the layer's
unit law), `canonical` (UnaryTerm canonicalization, idempotent),
`Section.descend`/`composite` from PFP.Rewriting as the substitution
substrate, rewrite rules as SemiThue/AtRule packets with Newman-style
termination-via-measure as the confluence obligation. Protected span
categories (PREAMBLE, GROUND_TRUTH, FENCE, EPILOGUE protected; STIMULUS,
PROMPT_BODY not) are this layer's guard data.

## Three worked workflows

### Omega Engine — exactness check as composition
Input: `Terms` (tolerance τ, exact integers) and proposals
`[p₁, p₂] : List Potential`.
Steps: `forge` → candidates `c₁, c₂ : Candidate`; `sieve(terms, cᵢ)` →
Verdict; for an accepted candidate, emit `Receipt(terms, cᵢ)`.
Constraints: measured defect computed in ℤ; acceptance iff defect ≤ τ
(`sieve_accepted_iff`); replay must reproduce the verdict on any channel
(`channel_independent_replay`).
Expected output/evidence: verdicts + receipt whose replay is equivalent to
the receipt's existence (`replay_iff_receipt`) — evidence class
kernel-checked for the fragment.
**Must reject:** composing `sieve` after a "narrative" operation that maps
`TraceEvent → Verdict` by projection — `narrative_can_erase_candidate`
shows the projection can lose the candidate, so the port (which must bind
the candidate) refuses the substitution: `IllTypedCompositionRefusal` on
the candidate-binding field.

### Woland — claim-hygiene audit
Input: a typed claim with declared `claim_scope` and `evidence_scope`
(Paper + Code ports).
Steps: Hella admits-or-ignores → `woland-scope-falsifier` guard at
PRE_SEAL → route choice (direct vs composed scanners, Woland, budget-
gated) → `woland-claim-audit` → findings merged by `glossa.merge_hits`
(ordered by file/line) → receipt with route, budget, and agreement data.
Constraints: falsifier predicate `NOT_SUBSET_FIELDS(claim_scope,
evidence_scope)`; candidate Unadmitted, AuthorityEffect None; a clean
scope comparison does not establish either declaration is true (the
instruction body's own fence).
Expected output/evidence: findings + receipt, evidence class
executable-check for the falsifier fixtures (4 pinned cases in
`catalog/contracts/v1/scope_falsifier_fixtures.json`), observed for
agreement rates (v5: 29/50).
**Must reject:** a composed plan that feeds the audit's Receipt output
back into its own Paper input slot (feedback) — the typed subset refuses
cycles; and any attempt to dispatch a second prepared run over the first
(the `model_control` admission failure: "Previous prepared dispatch must
not be overwritten").

### Symbol Game — demand rewrite over the wire
Input: an `Inscription` on the 38-glyph wire and two demand rewrites
`r₁ : DemandRewrite f g`, `r₂ : DemandRewrite g h`.
Steps: `parse` (wire → Inscription, roundtrip-checked) → `compose r₂ r₁`
→ apply → `canonical` → `render`.
Constraints: middle agreement `g` definitional on both sides; parse
refuses non-glyph characters (`parseGlyph` returns `none`); protected
spans are not rewrite targets.
Expected output/evidence: rendered inscription + the composed rewrite as
receipt data; evidence class kernel-checked (`parse_render`,
`canonical_idempotent`).
**Must reject:** `compose r₂ r₁'` where `r₁' : DemandRewrite f g'` with
`g' ≠ g` — refused not by a runtime check but by the theorem
`mismatched_middle_obstructs_composition`: no such composition exists.
Second rejection: a Fork with two terminal branches claimed to join —
`distinct_terminal_branches_have_no_join`.

## Concept disposition (adopt / merge / retire)

- **Adopted:** coloured planar multicategory framing; five-field ports;
  typed refusals; entry/discipline grading; DDC alphabet and six stage
  contracts; the 7 operands (with Open/Closed demoted to a status axis);
  the 8 guard anti-ops; instruction-admission v0.1; mutation-control
  policy; receipt/replay discipline; the 16 digested Woland lessons in
  `catalog/contracts/v1/lessons/` (each carries its own counterexample and
  correction — they are the layer's antibody set).
- **Merged:** YAML registries into their JSON canonical twins (YAML
  becomes generated view); `registry/roles.yaml` into
  `agent_capability_slices.json`; workflow-graph validation (Candidate C)
  into the core as the workflow layer; the two destination files
  (dictionary = vocabulary of record; contracts.py = custody record of
  the 10 Rust module contracts, ceiling LocalReplay).
- **Retired:** symmetric-operad claims for this estate; the empty
  composition matrix as an artifact (replaced by the admission-test
  obligation above); universal contractivity and `A ∘ H = EMPTY` as laws
  (dictionary already fences them as aspirations); residual-vocabulary
  variants beyond the 3-value core set (other values become per-layer
  extensions with owners); skill-garden higher-operad refoundation as a
  design (research questions only); `Witness`/`Remediation` as colours
  (pattern vocabulary, not registry colours).

## Migration sequence and compatibility obligations

1. **Freeze vocabulary** on the dictionary + this spec; no new colour,
   operation, or residual value without an inhabitant and an owner.
2. **Moscow first:** `omega_engine/moscow/operads/` already consumes
   `catalog/` live (see synthesis). Migrate *consumers to point at the
   consolidated schema* (`typed_capability.schema.json` as the one wire
   schema) before any source file moves. Catalog files do not move in
   this step.
3. **Manifest consumers:** re-point the three named tests
   (`test_canonical_skill_source.py`, ANA-311 budget census,
   `test_legacy_woland_projection.py`) at the destination copies of the
   three manifest files, run them, then the originals become eligible.
4. **pilot035:** re-point `omega_engine_woland/infrastructure/
   pilot035_check.py` and the EIS antibody bindings, or keep `data/`
   in place permanently as a fixture home — decision is Jeremy's; the
   files are 4 and load-bearing.
5. **Receipts and experiment records:** retained in place (paper HOLD on
   Tree 1; receipts count unclosed). Git history is the archive; no
   deletion is needed to consolidate the *system*, only the *sources of
   truth*, and those are the schema, signature, operand registry, and
   dictionary.
6. **Deletion gate (applies to every remaining file):** a file is
   deletion-eligible only when (a) its content is covered by a named
   destination artifact, (b) the dependency census shows no live consumer
   or the consumer was migrated and re-verified through its normal entry
   point, and (c) it is not a credit/attribution/license file. **No file
   in scope is a credit/license file** (census: none in any of the 13
   trees; the repo-root LICENSE is out of scope and untouched).

### Nano compatibility (named, open — not smoothed over)

Omega Engine Nano (`experiments/sg0/_omega_engines/omega_engine_nano`,
blobs identical at main and at `837c094e…`) **cannot load the 25-step
walk as-is**: `code/prompts.py` `load_plan()` (lines 58–72) enforces
exactly 20 numbered steps (`range(1, 21)`, line 68–69), fixes blind steps
at `(4, 16)` (line 66), and carries a `DEPENDENCIES` map for the 20-step
Two Rules campaign (lines 53–55); `PLAN_NAMES` (lines 47–52) limits basin
names to {Symbol Game, Antibody, Operad, Cross-examination};
`code/basins.py` `validate_basin_streak` refuses a 4th consecutive
same-basin dispatch. The required generalization is specified in
[nano_walk_plan.md](nano_walk_plan.md) as an open migration item. It was
**not** implemented in this pass (the clone is under an execution-risk
fence; no clone code was run or edited), and the walk is **not** claimed
runnable in Nano until that change lands and preview/offline validation
passes.

## Checks: run vs open

**Run in the authoring pass (reading/census class):**
- Full inventory of all 13 trees at pinned commits, reconciled with main
  (counts in the synthesis; receipts deepest leaves sampled — fenced).
- Destination dictionary and contracts.py read in full; contracts.py's
  check surface characterized from source (identity-only).
- Supplied-25-questions search in destination, source trees, paper/ledger:
  **not found** (three independent searches concur).
- Dependency census via connector code search: consumers listed in the
  manifest; catalog/manifests/data/governance all have live consumers.
- Credit/license census: none in scope.
- Nano loader constraints verified from source at `837c094e`/main
  (identical blobs), incl. the correction that the 20-step limit is an
  enforcement in `load_plan()`, not a hard-coded plan.

**Run at landing (2027-01-01, connector-only route):**
- Current main pinned: `a82897954b393a456462ea06994a6fe80d872111`;
  destination and all 13 scoped trees re-verified present via connector
  listings.
- Open-PR collision check: one open PR (#2009, "Eis, prompts, and
  operads reorg", 952 changed files) — **zero** files under the scoped
  prefixes or the destination; no collision.
- Per-file dependency re-check (connector code search at current main)
  for every deletion candidate in documentation/, contracts/,
  skill_operad/yaml/, registry/. The re-check found live consumers the
  pinned-commit census had not: Moscow code/tests reading
  `contracts/implementation_{sources,binding}_v1.json` and
  `documentation/architecture_class_inventory.json` at exact paths, and
  the Moscow **symlink** `omega_engine/moscow/operads/skill_operad/yaml`
  → `omega_engine_operads/skill_operad/yaml` with gates loading exact
  paths inside it. Deletions were executed **only** where the re-check
  cleared: 23 files (documentation 20, contracts 1, registry 2).
  Full record: disposition manifest, landing section.

**Open (not run, with reason):**
- `omega_operads_contracts.py` execution — **NOT RUN.** The landing
  route was connector-only (no repo code executed, by Jeremy's route
  choice after three clone-processing dispatches were stopped by
  execution-risk flags). Expected output if run in a cleared
  environment: `Validated 10 consolidated contracts` (from its
  `__main__`, read from source — a prediction, not a receipt).
- All Lean builds of the three uploaded files (not run; statements cited
  as they appear in the uploads, evidence class = supplied files with
  kernel-checked *form*; re-verification requires a Lean toolchain run).
- SQLite ledger inspection (23 + budget ledgers) — not opened.
- Receipts exact file count — deepest snapshot leaves unclosed.
- Nano preview/offline validation of the 25-step plan — requires the
  generalized loader; not implemented (see above).
- Consumer migration + re-verification (Moscow tests, manifest tests,
  pilot035) — not performed; files whose re-check found live consumers
  were kept, not deleted (see manifest).

## Open decisions for Jeremy

1. Tree 1 (`experiments/omega_engine/operads/`): the ANA-005-folder paper
   (§6) holds its receipts and bars deletion this pass; the commission
   asks for removal after verified coverage. Which governs?
2. `data/pilots/pilot035/` (4 files): migrate consumers or designate a
   permanent fixture home?
3. Associativity: fund the supported-triple witness work (Walk Q7–Q8) or
   leave substitution explicitly non-associative-claimed?
4. The paper/ledger in `atlas/ANA-005-OPERADS/` title themselves
   ANA-054 — out of scope here (a different commission), flagged only.
