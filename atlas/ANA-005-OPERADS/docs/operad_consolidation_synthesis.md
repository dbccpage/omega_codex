# ANA-005 Operad Consolidation — Evidence Synthesis

**Commission:** consolidate the operad materials of `dbccpage/omega_codex` into
`atlas/ANA-005-OPERADS/docs/`, recommend one operad system for Omega Engine,
Woland, and Symbol Game, and remove the originals once coverage and live
dependencies are verified.
**Status of this document:** evidence synthesis (Section 1 of the commission).
Companions: [operad_system_specification.md](operad_system_specification.md),
[operad_walk_prompt.md](operad_walk_prompt.md),
[nano_walk_plan.md](nano_walk_plan.md),
[disposition_manifest.md](disposition_manifest.md).
**AuthorityEffect: None.** Nothing here grants authority, promotes a supplied
value to a recomputed one, or promotes a shape-complete record to verified.

## Method and fences actually applied

- Every scoped tree was inventoried at its pinned commit and reconciled
  against current main. For all trees where blob sizes were compared, pinned
  and main agree (name/structure for receipts; byte-size for the rest). Main
  resolved to `d2b79bee…` in the local sparse checkout and to `ea87f858…` via
  the connector during the census window — main moved during the pass; the
  scoped trees' tree SHAs were identical at both.
- **Execution fence (blocker, recorded honestly):** the local clone failed an
  execution-risk check. No code, script, git command, or checker from the
  clone was executed in this pass — including
  `docs/omega_operads_contracts.py`. Its behaviour below is established by
  reading, not running. All "checks run" claims in this package are reading /
  census / connector-search checks. See the specification's check table.
- **SQLite ledgers were not opened** (23 × `ledger.sqlite3` in
  `experiments/omega_engine/operads/`, plus `budget.sqlite` files under
  `receipts/typed_planning_v*/live/`). Presence and size only; schema and rows
  uninspected. This is a named review gap, not a silent one.
- Three user-supplied Lean files (uploads, 2027-01-01) were used as grounding
  evidence, distinct from the pinned snapshots:
  `~/workspace/user/files/SymbolGame-c1adac1f.lean` (13,140 lines, namespace
  `SymbolGame`), `~/workspace/user/files/OmegaEngine-736f93fc.lean`
  (13,295 lines, namespace `OmegaEngine`),
  `~/workspace/user/files/Rewriting.lean` (949 lines, namespace
  `PFP.Rewriting`).

## Landing addendum (2027-01-01, connector-only route)

The package above was authored under the execution fence. Landing was
then executed **connector-only** (Jeremy's choice, 2027-01-01 19:02
EST): no clone processing, no git, no repo code run. Facts of the
landing, stated here so no surface describes the pre-landing state as
current:

- Base: main `a82897954b393a456462ea06994a6fe80d872111`. Open-PR
  collision check run at landing: one open PR (#2009, "Eis, prompts,
  and operads reorg") — **zero** of its 952 changed files fall under
  the scoped prefixes (`omega_engine_operads/`,
  `experiments/omega_engine/operads/`, `atlas/ANA-005-OPERADS/`).
- Every deletion candidate was re-checked at current main with
  connector code search. The re-check **overturned** several
  authoring-pass expectations: `contracts/implementation_sources_v1.json`
  and `implementation_binding_v1.json` are read by live Moscow code and
  tests at exact paths; the whole `skill_operad/yaml/` tree is live —
  `omega_engine/moscow/operads/skill_operad/yaml` is a **symlink** to
  it, and Moscow gates load exact paths inside it;
  `documentation/architecture_class_inventory.json` is read by a Moscow
  generator and two Moscow tests. Those files were **kept** (full
  per-file record in the disposition manifest).
- Deletions actually executed on the landing branch: **23 files**
  (documentation 20, contracts 1, registry 2; yaml 0, migration 0).
- `omega_operads_contracts.py` was **not executed** in the landing
  either (connector-only route runs no repo code). Its execution
  remains an open check; the "Validated 10 consolidated contracts"
  string in the specification is a prediction from source reading,
  **not a receipt**.

## Inventory totals (mechanical census from listings)

| # | Tree (pinned commit) | Files |
|---|---|---|
| 1 | `experiments/omega_engine/operads/` (`4ed9922a…`) | 166 |
| 2 | `omega_engine_operads/documentation/` (`54c21ca0…`) | 24 |
| 3 | `omega_engine_operads/contracts/` (`54c21ca0…`) | 3 |
| 4 | `omega_engine_operads/migration/` (`54c21ca0…`) | 1 |
| 5 | `omega_engine_operads/receipts/` (`54c21ca0…`) | ≈1,150 (see fence) |
| 6 | `omega_engine_operads/data/` (`be71ab77…`) | 4 |
| 7 | `omega_engine_operads/catalog/` (`be71ab77…`) | 60 |
| 8 | `omega_engine_operads/governance/` (`be71ab77…`) | 1 |
| 9 | `omega_engine_operads/manifests/` (`be71ab77…`) | 3 |
| 10 | `omega_engine_operads/skill_operad/_docs/` (`be71ab77…`) | 2 |
| 11 | `omega_engine_operads/skill_operad/yaml/` (`be71ab77…`) | 13 |
| 12 | `omega_engine_operads/registry/` (`649a1cb4…`) | 16 |
| 13 | `omega_engine_operads/skill_operad/json/` (`9c360680…`) | 9 |
| | **Total reviewed (listed + read or structure-read)** | **≈1,452** |

Receipts fence: the ≈1,150 figure is a manual tally of recursive listings.
The only unclosed sub-count is the deepest byte-snapshot leaves under
`receipts/oewas007_20261010/planning_default_ic/` (`*_before/`, `*_inputs/`,
`predecessor_bytes/` trees, sampled at one file per epic-domain directory).
Because the receipts count is not exact, **no deletion count for receipts is
claimed** and receipts are not deletion-eligible in this pass (see also the
paper's own HOLD, below).

## The workflow the evidence actually shows

Reconstructed identically from `documentation/typed_workflow_v1.md`,
`documentation/typed_workflow_planning.md`,
`documentation/typed_canonical_contracts_v1.md` (all @ `54c21ca0`), and the
receipt families that record it running:

1. **Inputs.** Strict wire requests. Planning:
   `oeop.workflow-planning-request.v1` — ordered inputs/outputs each carrying
   `name, colour_id, schema_ref, schema_digest, validator_ref,
   validator_digest`, plus allowed operation IDs/effects/tools and search
   limits (defaults 32 occurrences, depth 8, 10,000 states, 3 candidates).
   Workflow: `oewas.typed-workflow.v1` nodes (unique `node_id`,
   `operation_id`, `source_digest`, `operation_digest`), bindings
   child→parent at the ORIGINAL slot, `root_node_id`, ordered free inputs.
   Ingress refuses duplicate decoded keys, unknown fields, coercible wrong
   types (`receipts/oewas_006_raw_ingress_20261010*`, mutation-verified).
2. **Terms.** (Repo `AGENTS.md` renames "admission" → "terms"; the code and
   receipts still say admission. Existing names stay until their own rename
   PR.) Every candidate is produced **Unadmitted, `AuthorityEffect: None`**;
   compilation performs no execution, provider call, or state transition.
   Signed consumption is a separate port: `governance/instruction_admission/
   v1/README.md` @ `be71ab77` specifies human-signed instruction-plan
   admission (sole schema `oewas.woland.instruction_admission.v0.1`, sole
   decision `APPROVE`, OpenSSH detached `.sig`, external `allowed_signers`,
   recheck on each dispatch) and states a signature is not a semantic proof
   and that the directory grants no live execution.
3. **Routing.** Woland owns attempts, budget, and route choice. Claim-hygiene
   routing is the worked example: direct route (one call sees both inputs)
   vs composed route (separate prose + code scanners, merged findings)
   (`catalog/claim_hygiene_pilot_v{1,2}.json`; run history in
   `documentation/claim_hygiene_*.md`: v2 refused `PROVIDER_HTTP_402`,
   0 pairs; v3 all 75 Anthropic responses failed strict JSON, INCOMPLETE;
   v4 structured-JSON rerun, 43 comparable pairs, 27 agreements (62.79%);
   v5 retained rescore with **zero new provider calls**, 50/50 pairs,
   29/50 agreements).
4. **Composition.** `compile_candidate_plan` does exact five-field port
   matching (colour, schema ref, schema digest, validator ref, validator
   digest; display names excluded). The planner consumes each external input
   exactly once, preserves slot order, and refuses copying, dropping,
   permutation, feedback, sharing (`SHARED_OUTPUT_UNSUPPORTED`), cycles,
   disconnected nodes, competing producers. Substitution law as recorded:
   nested `(θ∘ᵢφ)∘ᵢ₊ⱼψ = θ∘ᵢ(φ∘ⱼψ)`; a nullary child shifts later slots to
   `k−1` (`documentation/typed_workflow_v1.md`).
5. **Checking.** Native graph port (`graph.rs` via `ValidateWorkflowsHandler`)
   must be checked in full — a stage list alone is not permission. Refusal
   codes include `SOURCE_DIGEST_MISMATCH`, `OPERATION_DIGEST_MISMATCH`,
   `DUPLICATE_NODE_ID`, `ROOT_NODE_MISSING`, `SLOT_OUT_OF_BOUNDS`,
   `DUPLICATE_SLOT_BINDING`, `UNREACHABLE_NODE`, `ENTRY_BOUNDARY_MISMATCH`,
   `GRAPH_INVALID`. Digests bind canonical bytes
   (`oewas.sorted-ascii-json.v1`); the candidate digest commits the actual
   ordered instruction strings, closing the equal-length body transplant.
6. **Receipt.** Result `{plan, workflow_digest, occurrence_order,
   native_report}` with `native_source_binding: not_attested_by_this_command`
   recorded explicitly. Receipt directories are replayable offline
   (`replay_deterministic_report`, `replay_comparison_v2`, `verify_rescore`)
   only against the exact recorded implementation + native binary bytes.
   A digest is custody, not authentication or admission.

## Operation inventory (extracted)

**Colours — one closed historical set of 10:** State, Proof, Paper, Code,
Contract, Receipt, Ledger, Diagram, Audit, Post
(`skill_operad/json/operad_signature.json` @ `9c360680`;
`skill_operad/_docs/SEMANTICS_MAP.md` §1 @ `be71ab77`: "no more may be invented
without a skill that inhabits it"). The signature carries 10 identity
operations `id_<colour>` (arity 1, `equivariant: true`, residual `unknown`)
and 128 operations with typing metadata, of which only 16 carry invocation
grading. Known internal drift, flagged by the corpus itself: the operand
registry uses `Open`/`Closed` as colours; `02_colours_and_wires.yaml` marks
the 10 colours PROPOSED (Rust `OperadColour` accepts any name); residual
vocabulary exists in three conflicting versions (4 Python values vs 8 schema
values, `03_operations.yaml`); the 8 `--contractive` meta-operads all declare
residual `unknown` (`04_signature_families.yaml`).

**Composition, as implemented (not as named):** `B ∘ᵢ A` is legal iff A's
target colour equals B's i-th source colour; slots are ordered; nothing is
equivariant in practice. Typed refusals: `IllTypedCompositionRefusal`,
`MissingColourRefusal`, `NonMonotoneResidualRefusal` (`SEMANTICS_MAP.md` §4).
Grading law: an `entry` skill may invoke `discipline` skills, never another
`entry` (§3). The corpus's own correct name for the whole structure is a
**coloured non-symmetric multicategory with partial, typed substitution**
(`_docs/OWNERSHIP.md` @ `be71ab77`; `operads_master_dictionary.md`).

**The composition matrix is empty where it matters:**
`skill_operad/json/composition_matrix.json` @ `9c360680` has
`compositions: []`, `associativity_laws: []`, `composites: []`, and exactly 3
synthesized meta-skills, all `provisional`:
`meta-proof-to-paper-verifier` (Proof, Code → Paper),
`meta-law-contract-enforcer` (Contract, Code → Audit),
`meta-residual-harmonic-optimizer` (Ledger, Audit → Receipt).
Associativity is **open**: the previous witness depended on a deleted workflow
operation (`SEMANTICS_MAP.md`, "Honest limits").

**Operands (7, canonical registry `skill_operad/json/operand_registry.json`
@ `9c360680`):** `op_exact_cochain_coboundary_repair` (Open→Closed, motif CR),
`op_f2_gauge_board_classification` (Audit→State, ID),
`op_meron_surgery_sign_inversion` (Open→Closed, CM),
`op_unpromoted_candidate_template` (Open→Closed, EM, candidate),
`op_woland_hermetic_task_evidence_attestation` (Code+Audit→Receipt, CE),
`op_woland_strict_typed_input_refusal` (Code→Audit, CR; emits
`RefusalRecord(code='BAD_STEP')`),
`op_lean4_constructive_kernel_axiom_audit` (Proof+Code→Receipt, CP).
DDC alphabet [E, R, C, I, Λ, D, M, T] = [ExactRepair, ResidualProjection,
ContextExposure, Integration, Lift, Descent, Refusal, Terminalize]; repair
stages only [C, R, E, I, M, T] (`03_operations.yaml` @ `be71ab77`). The six
DDC code-repair stage contracts are executable-shaped records in
`catalog/contracts/v1/ddc_code_repair_{c,e,i,m,r,t}.json` @ `be71ab77`.

**Guards / anti-ops (8, `skill_operad/yaml/op_inventory.yaml` @ `be71ab77`):**
`glossa.refuse_missing_claim_envelope`, `sfh.refuse_bare_except` (SFH-PY-001),
`sfh.refuse_pass_handler` (SFH-PY-002), `sfh.refuse_rust_unwrap` (SFH-RS-001),
`gti.refuse_sys_path_hack`, `gti.refuse_duplicate_test_basename`,
`ara.refuse_unrecomputed_hash`, `ara.refuse_undeclared_omission`. Ops are
arity 1–2 over colours/subcolours, all `binding.kind: host`.

**Registry extremes (`registry/capabilities.yaml` @ `649a1cb4`):** most
packages arity 2 ([State, Audit|Code] → Receipt); `meta-operad-verifier`
arity 0 ([] → Audit); `omega-old-man-red-team` arity 5 (Paper, Code, Proof,
Contract, Receipt → Audit, residual contractive). Every registry/schema file
carries `authority_effect: None`; `registry/rule-authority-nonminting.md`
AGT-AUTH-0002: "Every model-backed receipt has authority status None."

## The Lean grounding (user-supplied uploads, 2027-01-01)

These are the strongest evidence in the corpus, because they are
kernel-checked statements, not records about checks:

- **SymbolGame** (`SymbolGame-c1adac1f.lean`): 38-glyph wire —
  `glyph_universe_count : glyphUniverse.length = 38`, `glyphUniverse.Nodup`,
  `parse_render` roundtrip (lines 47–95). `DemandRewrite` (line 121) with
  `compose` (line 126) and the obstruction theorem
  `mismatched_middle_obstructs_composition` (line 157): composition is
  refused by theorem when the middle types disagree. `LiftForget` (line 133)
  with `old_image_law` and `lift_injective`. `UnaryTerm.canonical` with
  `canonical_preserves_meaning` / `canonical_idempotent`. Projection
  obstruction: `Obstructs`, `FiberConstant`, `decoder_unique`,
  `obstruction_survives_postprocessing`, and the finite fixture where the
  extended report decodes the query while still hiding identity
  (`finite_extended_check`, by `decide`). `ReplayResult` with
  `collision_prevents_verified_replay` — a collision in the report blocks
  verified replay, in the kernel.
- **OmegaEngine** (`OmegaEngine-736f93fc.lean`): exact cochain fragment —
  `V3`, `E3`, `d0`, `curl`, `curl_d0`, `exact_iff_curl_zero`,
  `min_residual_eq_abs_curl` (lines 67–150): the minimum L1 residual over all
  potentials equals |curl|, i.e. the obstruction *is* the optimal residual.
  `Terms` / `Candidate` / `forge` / `sieve` / `Verdict` (lines 195–235) with
  `sieve_accepted_iff`; `Receipt` as a **Prop structure** (line 237) with
  `replay_iff_receipt` and `channel_independent_replay` (lines 241–274).
  `narrative_can_erase_candidate`: the narrative projection of a trace can
  lose the candidate — receipts must bind the candidate, not the story.
  `OmegaEngine.PFP`: stage specs with prerequisite ordering theorems,
  `route : Terminal → RoutingTerminal`, `verified_requires_host_pass`,
  `handoff_has_no_authority`. `OmegaEngineV0`: PromptGeometry routing
  (`route` by entropy score), `ProofOutcome`, `verified_output_is_sound`.
- **PFP.Rewriting** (`Rewriting.lean`): `Same` / `forcedLift` /
  `replayNecessary` (lines 70–83) — if a test separates two inputs, any
  replay of a task through a view that identifies them is impossible;
  `SemiThue` / `AtRule` packets; `Dialect` / `Role` / `Span` / `Entry` with
  book/decode `lossless`; `Codec.noCollision`; `Path` / `Join` / `newman`
  (confluence from a decreasing measure); `Section` with `cancel`,
  `descend`, and `composite` — section composition is the rewriting
  substrate's own operad-shaped composition, with a retraction law.

## Candidate invariants — stated so they can fail

| Invariant | Stays fixed | Across | Conditions | Falsifier |
|---|---|---|---|---|
| Colour-matched slot substitution | output colour of the outer op; ordered slot splice | any admitted composition | inner output colour = slot colour; five-field port agreement | a recorded admitted composition whose ports disagree on any of the five fields |
| Authority non-minting | `AuthorityEffect: None` on every candidate, receipt, handoff | routing, composition, replay, promotion | always | any record in scope carrying authority ≠ None that the system accepts (none found; AGT-AUTH-0002) |
| Replay ⇔ receipt (OmegaEngine fragment) | verdict under replay | channel change (`channel_independent_replay`) | exact `Terms` and `Candidate` | a candidate whose replay verdict differs across channels — the Lean theorem says none exists in the fragment |
| Collision blocks verified replay | refusal | postprocessing of the report | report collision on a query-separating pair | `collision_prevents_verified_replay` would fail to typecheck |
| Residual = obstruction (OE fragment) | min L1 residual = \|curl\| | choice of potential | the V3/E3 fragment only | a potential with residual < \|curl\| — excluded by `l1_residual_lower` |
| Slot-shift law | indices after substitution | nesting, nullary children | ordered slots, 0-based | the OEWAS-002 mutation that removed the nonzero slot shift went RED (1 failed) — the law is load-bearing in the Python surface |
| Associativity of substitution | iterated substitution result | the live workflow corpus | — | **OPEN / currently unsupported**: composition matrix empty, prior witness's operation deleted. Not an invariant yet; a research question (Walk Q7–Q8). |

Evidence classes kept separate throughout: kernel-checked (the three Lean
files), executable-check-observed (mutation suites, host checks, charpoly /
Hamiltonian checkers in `experiments/…` run records), observed regularity
(claim-hygiene agreement rates), proposal (everything in the specification
marked as such).

## Counterexamples and failed runs that changed decisions

- **Hamiltonian checker rejected the first checked candidate** with 11 exact
  mismatches (J expected `2/1`, observed `1/1`;
  `hamiltonian_pilot/00_hamiltonian_checked_v1/calls/000.matrix_check.json`
  @ `4ed9922a`); the host-matrix control accepted with 0 mismatches
  (`05_hamiltonian_host_matrix_v1/host_matrix.json`). → The checker, not the
  candidate generator, is the design's centre of gravity.
- **Charpoly pilot:** first candidate rejected `RATIONAL_NONCANONICAL`,
  repair rejected `MALFORMED_JSON`, `final_answer_certified: false`,
  `native_executed: false` (`charpoly_pilot/00_checked/host_checks.json`).
  → Canonical-form refusal is a first-class operation outcome, not an error.
- **`model_control_20261110` admission failure:** "Previous prepared dispatch
  must not be overwritten", 0 calls dispatched; repaired run follows as a
  separate directory, original retained. → Dispatch-once is a guard with a
  receipt, and repair = new run, never overwrite.
- **Source-contract experiment found a real bug:** admission compared a stale
  task-shape digest instead of recomputing it
  (`documentation/source_contract_experiment_v1.md`). → Digests must be
  recomputed at admission, never trusted from the candidate.
- **Mutation suites (guard removed → RED → restored, SHA-pinned):**
  OEWAS-002 workflow 4/4 detected (incl. the slot-shift mutation above);
  OEWAS-006 raw ingress 5/5 (duplicate-key, recursion, persona, raw-digest);
  native lifecycle 2/2 (schema/executor digest weakening); OEWAS-003
  recovery 4/4 (dedup, SQL authorizer, envelope digest, ledger pin);
  typed-contract audit 4 (one bypass still refused downstream with
  `REQUEST_MISMATCH` — defence in depth, recorded as such, not as a pass of
  the bypassed guard). Hella's own qualification is preserved verbatim in
  spirit: three guard bypasses replaying the same 20-case file are "not 60
  distinct cases."
- **Claim-hygiene chain v2→v5** (402 refusal → format failure → structured
  rerun → retained rescore): no failure was overwritten or relabelled.
  → The consolidation adopts the same rule for itself.

## Duplicates, drift, and governing sources

- **YAML ↔ JSON twins:** `yaml/operad_data_type.yaml` is the schema twin of
  every `skill_operad/json/` document; `registry/capabilities.yaml` ↔
  `json/capability_catalog.v1.json` + `json/operad_signature.json`;
  `registry/lifecycle.yaml` ↔ catalog `entrypoint_state`;
  `registry/roles.yaml` ↔ `json/agent_capability_slices.json` (same 12 agent
  IDs); `yaml/operad_types/05_operands.yaml` ↔ `json/operand_registry.json`
  (same 7 operand IDs). **Governing source:** the JSON registry is canonical
  for operands (`registry/operand-registry-source.md` declares
  `skill_operad/json/operand_registry.json` canonical); the YAML schema
  governs document *shape*; where they disagree on vocabulary (residuals,
  colours), neither governs — the drift is recorded, not resolved by fiat.
- **Destination contracts file:** `docs/omega_operads_contracts.py` holds 10
  Rust-file contract records migrated from twins at `9a75d93d…`. Reading
  establishes: `ContractModel` never declares `authority_effect`,
  `evidence_ceiling`, or `does_not_own` (they survive only via
  `extra="allow"`, unvalidated), and `validate_contracts()` checks only
  module/key identity and distinct contract IDs. It is a custody record with
  a thin identity check — **not** a checker of composition, colours, or the
  named Rust symbols. The original YAML-sibling validation no longer applies
  (its own docstring). It was **not run** in this pass (execution fence).
- **Dictionary drift:** `operads_master_dictionary.md` defers the broader
  landscape to "the ANA-054 paper" via `../paper.md`; the ANA-005 folder's
  `paper.md`/`paper_claim_ledger.md` in fact title themselves
  **ANA-054-OPERADS** (claims ANA054-C01–C36). The dictionary also records
  that the pattern catalog already moved to
  `omega_engine/moscow/operads/encyclopedia/patterns/` — i.e. part of this
  estate has a live Moscow home already (see Dependencies).
- **Paper HOLD:** the ANA-005-folder paper (§6) states Tree 1
  (`experiments/…`) receipts are HELD and **no Tree 1 file is
  deletion-eligible in this pass**. This conflicts with a blanket reading of
  the consolidation commission; the HOLD is reported to Jeremy as an open
  decision, not overridden. Paper and ledger were **not modified** by this
  pass.

## Dependencies that block removal (census summary)

`catalog/` is **live**: `omega_engine/moscow/operads/` consumes it in code
and tests (`typed_capabilities_v1_support.py`, `woland_operand_source.py`,
`ddc_code_repair.py`, `claim_hygiene_family.py`,
`woland_candidate_plan_support.py`, and their unit/integration tests);
Rust hosts `omega_engine/crates_rs/omega_woland/src/instruction_plan.rs` and
`omega_symbol_game/src/woland_live_admission.rs` consume `operands/v1`.
`manifests/` files each have a named live test consumer
(`test_canonical_skill_source.py`, `atlas/ANA-311-MAJORANA/code/
test_skill_budget_census.py`, `test_legacy_woland_projection.py`).
`data/pilots/pilot035/` is consumed by `omega_engine_woland/infrastructure/
pilot035_check.py` and bound to two EIS antibody definitions.
`governance/instruction_admission/` is consumed by schema name across
`omega_engine/moscow/operads/application/*instruction_admission*`.
`operads_master_dictionary.md` is cross-referenced by 26 encyclopedia files
under `omega_engine/moscow/operads/encyclopedia/operads/`.
Full per-path census: [disposition_manifest.md](disposition_manifest.md).

## The 25-question list: not supplied

Three independent searches (destination docs, all 13 source trees,
ANA-005 paper/ledger) found **no supplied list of 25 research questions**.
Jeremy confirmed (2027-01-01 18:22 EST) that he would not choose a
particular 25 and directed that the questions be constructed from the three
Lean files, starting from how multicategories and coloured operads would be
useful in a system like this one. The walk in
[operad_walk_prompt.md](operad_walk_prompt.md) is therefore labelled
**constructed by Arlo from the Lean files**, with the speculation boundary
marked where the arc leaves corpus evidence.

---

## SG0 Walk Findings (Mined from Retired `experiments/sg0/walks/` Sources)

**AuthorityEffect:** `None`. Deduplicated from `regge_walk_expedition_i/ii` and `plan_and_results.md` (`TR-007`, `TR-011`, `TR-015`).

- **Basin-escape operad vocabulary (`regge_walk_expedition_ii`, candidate specs — not yet formally verified):**
  `OP-EXPLORE` (generate ordering-sensitive demand distinguishing `Q`-equivalent presentations), `OP-SEPARATE` (finite separating witness), `OP-COMPARE` (Branch A vs B on identical demand `D`), `OP-EXHAUST` (bounded modulus/column family sweep), `OP-LIFT` (licensed carrier enlargement from witnessed factor-through failure), `OP-FORGET` (record what `(Q, rho) -> Q` discards), `OP-COUNTERMODEL` (preserve alternatives to uniqueness), `OP-LOCALIZE` (elementary face presentation residual), `OP-PRESENTATION-TEST` (face subdivision keeping edge maps), `OP-RENAME-ORBIT` (bijective local renaming orbits), `OP-CONGRUENCE-QUOTIENT` (lossy quotient compatibility), `OP-MINCLOSE` / `OP-PATHCOMPARE` / `OP-OBSCOMPLETION` (weighted directed-graph closure and partial metric completion), `OP-SYNC`, `OP-TRANSITION-COMPOSE`, and `OP-CONDITION`.
- **Two Rules composition observations (`plan_and_results.md`):**
  - `TR-007` (**host-checked**): first rewrite and composite both lost a protected readout while the second preserved it — illustrates that testing composition requires *both* component operations to be individually lawful first.
  - `TR-011` (**host-checked**): four-point relation satisfied supplied formulas while falsifying one; broader repair-commutation requires aligned terms.
  - `TR-015` (**host-checked**): total fixed-domain tables already decide witness existence on a finite example; operadic claims of minimality or necessity require a competing non-operadic control.

