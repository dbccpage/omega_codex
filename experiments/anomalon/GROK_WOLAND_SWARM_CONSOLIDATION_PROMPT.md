# Grok Prompt: Consolidating 4 Swarm Experiments into `woland_swarm`

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Terms (`holds_on`, `supplies_terms`, `Receipt`):** This prompt package has force only on its declared workspace inspection **terms** (`holds_on`: file counts, filenames, and claim ledgers directly observed under `experiments/anomalon/architecture_review` [`721` files], `experiments/anomalon/swarm` [`10` files], `experiments/qm_reasoner` [`17` files], and `experiments/myasi` [`41` files], plus pinned `leanprover/lean4:v4.33.0`; `supplies_terms`: a self-contained execution brief for Grok to organize all four directories into a single `experiments/woland_swarm` folder using two 10-subagent teams). Prompt text carries zero verification or execution authority until outputs compile and pass checks on disk.

---

## Copy-Pasteable Prompt for Grok

**Code to review:**
code\rust\anomalon\swarm3_pilots

**Additional Files to Review:**
experiments\0_u0_u1_genesis_results\0_jeremys_insanity
experiments\0_u0_u1_genesis_results\06_woland-receipt
experiments\0_u0_u1_genesis_results\finite_record_controls
experiments\0_u0_u1_genesis_results\code
experiments\0_u0_u1_genesis_results\lean4
experiments\0_u0_u1_genesis_results\reading_path
````markdown
You are acting as the Lead Swarm Architect for `omega_codex`. You will execute an autonomous, source-first consolidation of **four experimental swarm folders** (`789` files total on disk) into **one surviving swarm architecture** housed in a single final directory: `experiments/woland_swarm` (or `experiments/anomalon/woland_swarm` if you verify and document that parent placement — choose one, document it in `FILE_INVENTORY.md`, and keep no duplicate copies).

Do **not** commit, push, merge, or delete any of the four source folders until **Phase 5 verification passes 100%** and you have confirmed every non-generated file's disposition in your SHA-256 inventory.

---

## 0. Constitutional Terms & Constraints (Non-Negotiable)

1. **Terms Vocabulary (`AGENTS.md`):** A result has force only **on terms** (`Terms`, `holds_on`, `supplies_terms`, `Receipt`). Never use `presupposition`, `known condition`, `axiom` (in prose), `first principles`, `transcendental`, or prose `admission` (existing identifiers in code stay intact until renamed). Always use `Terms` and `Receipt`.
2. **Authority Firewall:** Every swarm controller, verifier, Python harness, and Lean theorem output carries `AuthorityEffect: None`. No LLM reply, dashboard, score, entropy, or local check self-authorizes external writes, merges, or truth promotion.
3. **Claim Hygiene (Strict):** Never use forbidden hype words (`proves`, `guarantees`, `mathematically verifies`, `fundamentally`, `true intelligence`, `impossible`, `universal`, `flawless`, `perfectly`, `clearly`, `obviously`, `simply`, `merely`, `weaponized`) unless inside an exact quoted historical source title or rule name. Every summary and paper section must keep separation between: (1) what the check supports, (2) what it does not support, (3) the narrowest defensible claim, and (4) the next test needed.
4. **Source-First & Zero Tautologies:** Read actual files before classifying them. Every Python module must run on `py -3.12` using exact integers / `fractions.Fraction` in canonical/decision paths (**zero floats** in state hashes or grading, **zero mocks**, explicit `--basetemp` cleaned after `pytest`). Every Lean 4 file must compile cleanly under the pinned repo toolchain (`lean-toolchain`: `leanprover/lean4:v4.33.0`) with `import Init` only (zero Mathlib), `-DwarningAsError=true`, `0` `sorry`, `0` custom axioms, and explicit `#print axioms` output. Never claim a theorem from a tautological hypothesis such as `eff = .none -> eff != .kernelCertified`.

---

## 1. Source Corpus & Observed Concepts to Adjudicate (`789` Files Total)

Inventory and adjudicate every file and every competing swarm concept across these four directories:

1. **`experiments/anomalon/architecture_review`** (`721` files: `162` `.md`, `96` `.py`, `73` `.lean`, `239` `.json`, `33` `.rs`, plus `24` compiled `.exe`/`.pdb`/`.rlib`/`.rmeta` build outputs under `swarm3/der10568_unit_catalogue_pilot/rust/target/debug/` that MUST be inventoried as build artifacts and excluded from surviving source transfers)
   - **Concept 1 — Alpha Engine (`099_project_anomalon/000_the_alpha_engine_replayable_harness/`):** Three-phase separation (**proposal**, **evaluation**, **authorization**), deterministic finite event fold, symmetric refusal receipts, and Rust/Python parity.
   - **Concept 2 — GENESIS-007 & Typed Audit Complex (`099_project_anomalon/001_fully_governed_and_auditable_agentic_ai_systems/`, `self_derivation_sigma_omega.md`, `self_maintaining_reasoning_architecture.md`):** Seven-stage deterministic perimeter (Intake -> Local Declarations -> Proposed Change -> Independent Check -> Guard Review -> Continuation -> Closure), cochain complex $C_\Omega^\bullet$ (`d_{k+1} d_k = 0`), rank visibility ($\operatorname{rank}(QD) = \operatorname{rank}(D)$), and P1–P5 self-maintenance pillars.
   - **Concept 3 — Swarm3 (`swarm3/`, `swarm3_pilot_evidence.md`):** `2R + 4` model-turn slot schedule (`8` slots for 2 rounds), Stage 9 (`adaptive-16` / `heldout-16`) & Stage 10 adoption gate, plus empirical obstructions (`TFQ-2520`: 22 local sections / 0 global assignments of 256; `DER-10568`: 27,073 vs 27,109 members and 0/8,526 nonempty graph links; `review_293.md`: `p=5` / `p=7` phase-kernel non-affine counterexamples).
   - **Concept 4 — Non-Woland Witnessed Reasoning Swarm (`non_woland_swarm_design.md`):** Five functional seats (`Construct`, `Discriminate`, `Check`, `Critique`, `Integrate`) with blind initial context isolation prior to candidate sealing, running independently of Woland on Alpha + Operations ports.
2. **`experiments/anomalon/swarm`** (`10` files: `swarm.md`, `swarm_claim_ledger.md`, `swarm_claim_ledger.yaml`, `swarm_change_log.md`, `README.md`, `docs/sources.md`, `docs/reproduction.md`, `code/replay.py`, `lean4/Swarm.lean`)
   - **Concept 5 — Woland-Specialized Witnessed Reasoning Swarm (`SW-01`..`SW-13`):** Combines Concepts 1–4 as a strict specialization of `OmegaEngineWolandSwarm` (`woland.research` / 22-role Retinue + Teamwork v4), binding `SW-01` quotient factorization, `SW-02` carrier collision, `SW-03` linear defect visibility, `SW-04` three-bit triangle obstruction, `SW-05` bounded recursive stasis (`<= N-1`), `SW-11` future-preserving memory, and crash-safe reservation-before-dispatch event journal.
3. **`experiments/qm_reasoner`** (`17` files: `paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`, `spec_oe_woland_rust_005_quantum_deliberation_and_density_geometry.md`, `epic_oe_woland_rust_005_quantum_deliberation_and_density_geometry_plan.md`, `extreme_quantum_cognition_machines_for_deliberative_decision_making.md`, `quantum_algorithms_for_equational_reasoning.md`, `quantum_mechanics_and_deliberative_reasoning_research_report.md`, `lean4/QuantumReasoningCore.lean`, `lean4/QuantumReasoning.lean`, `docs/quantum_reasoning_mathlib_sketch.lean`, `code/qr_finite.py`, `code/tests/test_qr_finite.py`, `evidence/qm_reasoner_verification_receipt.json`)
   - **Concept 6 — Finite Quantum Deliberative Reasoner (`QR01`..`QR18`):** Pooled density matrices, combinatorial edge Laplacian $L_r = r^2 - r$ for Hermitian tripotents, uniform orbit-state overlap $|\langle X \mid Y \rangle|^2$, EQCM Jaynes product readout + ridge observable, Born/Lüders seeded measurement, `v_Q > 2 -> triggerSocraticElenchus` trajectory gate, Majorana/MUB layers — alongside recorded scope boundaries (`docs/quantum_reasoning_mathlib_sketch.lean` uncompiled Mathlib sketch; `QR18` tautological `.none` constructor warning; classical-data-only non-physical scope).
4. **`experiments/myasi`** (`41` files: `PROPOSAL.md`, `READING.md`, `README.md`, `myasi.py`, `test_myasi.py`, `Myasi.lean`, `reports/{README.md, adversary*.md, counterexamples.md, glyphs*.md, partial-domains.md, antibody_transport.md, lean/ReportMinimum.lean, lean/ReportObstruction.lean, checks/*.py, intervention_indistinguishability/*, new_evidence/*}`)
   - **Concept 7 — MYASI Staged Witness Machine (`MSS-N`):** Staged tower $S(0), S(1), \dots$ with four moves (`discharge`, `build`, `enlarge` by $k_i \ge 1$ fresh glyph types, `refuse`), demand account $s_{\text{next}} = s - d + b$, report-fiber constant decoder & $K$-tag width lower bound, component-count repair (`edge = 1`, `loop = 0`), `xrx` refusal, and strict separation of `passed locally`, `holds jointly`, `authorized`, and `actually ran`.

*(Also verify live Rust/Moscow context in `experiments/anomalon/WOLAND_CRATE_BOUNDARY_REVIEW.md` and `experiments/anomalon/woland/DESIGN.md` so the surviving `woland_swarm` design plugs cleanly into the thin `woland.exe` crate boundary.)*

---

## 2. Four Explicit Goals & Phased Workflow

### Goal 1 — Complete File Inventory (Run Before Any Moves or Deletions)
Produce `woland_swarm/FILE_INVENTORY.tsv` and `woland_swarm/FILE_INVENTORY.md` listing **every single file** (`789` total) across all four source directories with:
- `source_path`, `source_folder`, `sha256`, `bytes`, `file_kind` (`doc` / `python` / `lean4` / `rust` / `data` / `build_artifact`),
- `concept_id` (`C1`–`C7`),
- `disposition` (`WINNING_ABSORB`, `SUPERSEDED_MERGE`, `LOSING_RETIRE`, `EXCLUDED_BUILD_ARTIFACT`),
- `target_path_in_woland_swarm` (or `NONE`), and `losing_id` (if retired/superseded).

### Goal 2 — Single Final Directory (`experiments/woland_swarm`)
Consolidate all surviving specifications, Lean 4 formalizations, Python reference runtime & tests, claim ledgers, and negative-control fixtures cleanly into **`experiments/woland_swarm/`** using the structure below. Only **after** Phase 5 passes (`pytest`, Lean `v4.33.0`, SHA-256 accountability check) may you delete the four source folders (`experiments/anomalon/architecture_review`, `experiments/anomalon/swarm`, `experiments/qm_reasoner`, `experiments/myasi`). Keep a copy of `FILE_INVENTORY.tsv` inside `experiments/woland_swarm/` proving 100% file accounting.

Target layout of `experiments/woland_swarm/`:
- `README.md` — concise map & exact reproducibility commands
- `FILE_INVENTORY.tsv` & `FILE_INVENTORY.md` — full `789`-file custody ledger
- `paper.md` — authoritative specification of the winning `woland_swarm` concept
- `paper_claim_ledger.md` & `paper_claim_ledger.yaml` — claim table (`WS-01`..), exact `holds_on` terms, checks, and open obligations
- `paper_change_log.md` — exact audit trail of consolidation decisions
- `LOSING_IDEAS.md` & `losing_ideas.yaml` — single unified register of **every losing idea** across Concepts `C1`–`C7`, citing exact files, claims, and why each lost (counterexample / theorem / empirical failure / architectural redundancy)
- `lean4/lean-toolchain` (`leanprover/lean4:v4.33.0`), `lean4/lakefile.toml`, `lean4/WolandSwarmCore.lean`, `lean4/WolandSwarmMachine.lean`
- `code/woland_swarm/` (domain/controller/replay/receipts/ports in pure exact integer/rational Python `3.12`)
- `code/tests/` (zero-mock falsifiers, negative controls for every losing idea, and mutation-kill checks)
- `verification_receipt.json` (`AuthorityEffect: None`)

---

## 3. Team Architecture: Two 10-Subagent Teams (Disjoint File Ownership)

Coordinate through one Lead Architect coordinator. Assign strict non-overlapping file write scopes to every seat so zero merge collisions occur:

### Team A — Architecture, Lean 4 Formalization & Python Engine (`A1`–`A10`, 10 Subagents)
1. **`A1` Corpus Inventory & SHA-256 Clerk:** Builds `FILE_INVENTORY.tsv` & `FILE_INVENTORY.md` (`789` files), separating `24` stray `target/debug/` artifacts and verifying 1-to-1 file coverage before/after consolidation.
2. **`A2` Architecture Synthesis Architect (`C1`–`C7` Merge Matrix):** Synthesizes the winning `woland_swarm` architecture (5 seats + 7-stage perimeter + event fold + Woland specialization + MYASI staged witness accountability + bounded recursive stasis + AuthorityEffect firewall) and resolves the Woland vs. Non-Woland controller ownership conflict via a clean `ProposalPort` / `WolandAdapter` seam.
3. **`A3` Lean 4 Core Formalizer (`lean4/WolandSwarmCore.lean`):** Formalizes and proves (`import Init` only, `0` `sorry`, `0` custom axioms) the finite algebraic obstructions & winning theorems: quotient factorization iff fiber constancy (`SW-01`/`MYASI`), carrier collision refutation (`SW-02`, `(0,0)` vs `(1,-1)`), 3-bit local-green/empty-global join (`SW-04`), chromatic $K$-tag width lower bound, component edge-vs-loop repair bound, and finite strict improvement horizon (`<= N-1`).
4. **`A4` Lean 4 State-Machine & Authority Firewall Formalizer (`lean4/WolandSwarmMachine.lean`):** Formalizes the deterministic 4-move witness-tower transition (`discharge`/`build`/`enlarge`/`refuse`), four-bit receipt separation (`passedLocally`, `holdsJointly`, `authorized`, `actuallyRan`), and **non-tautological** firewall invariants across ALL protocol constructors (`AuthorityEffect.none` preserved by every host transition).
5. **`A5` Python Event-Fold & Demand Register Builder (`code/woland_swarm/machine.py`, `fold.py`):** Implements exact replayable event fold, demand account $s_{\text{next}} = s - d + b$, `xrx` refusal, predecessor-digest chaining, and idempotent vs. conflicting action IDs.
6. **`A6` Python Seats, Context Isolation & Ledger Builder (`code/woland_swarm/seats.py`, `ledger.py`):** Implements the 5-seat protocol (`Construct`, `Discriminate`, `Check`, `Critique`, `Integrate`), sealed pre-reveal isolation between `Construct` and `Discriminate`, and `OPP-03` 3-state resource accounting (`PreflightRefused` releases at `0`; post-wire `OutcomeUnknown` holds reservation).
7. **`A7` Python Exact Obstruction & Decision Checkers (`code/woland_swarm/checkers.py`):** Implements exact rational linear defect rank check ($\operatorname{rank}(QD) = \operatorname{rank}(D)$), cochain complex $d_{k+1} d_k = 0$ check, triangle / `TFQ-2520`-style section join check, graph/chromatic fiber decoder, and exact rational quantum/Laplacian diagnostic readout (`QR06`–`QR10`, `AuthorityEffect: None` only).
8. **`A8` Woland / Thin-Binary Adapter (`code/woland_swarm/woland_port.py`):** Binds the Python reference controller to the thin `woland.exe` boundary (`WOLAND_CRATE_BOUNDARY_REVIEW.md` / `SwarmSpecializationV1` / offline fixture port) with zero direct physics/math coupling in the supervisor shell.
9. **`A9` Zero-Mock Test Suite & Negative Controls (`code/tests/test_woland_swarm.py`):** Tests every invariant, crash-recovery checkpoint, reservation hold on `OutcomeUnknown`, fiber collision, triangle empty global join, `xrx` refusal, and `>=1` mutation-kill check per invariant (zero `MagicMock`/`unittest.mock`).
10. **`A10` Build & Determinism Verifier (Team A Gate):** Runs `lean` / `lake build` (`-DwarningAsError=true`), checks `#print axioms`, runs `py -3.12 -m pytest`, and generates `verification_receipt.json` (read-only over `A3`–`A9` outputs).

### Team B — Adversarial Red-Team, Losing-Ideas Prosecution & Paper Team (`B1`–`B10`, 10 Subagents)
1. **`B1` Alpha Engine & GENESIS-007 Auditor:** Audits `architecture_review/099_project_anomalon/*` to catalog retired packaging, duplicate section numbering bugs, dangling `ENC-1252..1254` citations, and unproved self-derivation claims.
2. **`B2` Swarm3 & Non-Woland Conflict Prosecutor:** Audits `swarm3/*`, `swarm3_pilot_evidence.md`, and `non_woland_swarm_design.md` to extract why standalone heuristic/unwitnessed dashboard checks and unqualified operator classifications (`p=5` vs `p=7`) lose.
3. **`B3` `qm_reasoner` & Quantum-Deliberation Prosecutor:** Audits `experiments/qm_reasoner/*` (`QR01`–`QR18`, `extreme_quantum_cognition_machines...md`, `docs/quantum_reasoning_mathlib_sketch.lean`) to prosecute every losing/overclaimed quantum idea: uncompiled Mathlib sketches passed off as verified, `v_Q = 2` un-derived parameter gate, float-based density scoring in canonical paths, tautological `.none` constructors (`QR18`), and conflation of classical matrix arithmetic with physical hardware/quantum advantage.
4. **`B4` MYASI & Tower-Enlargement Prosecutor:** Audits `experiments/myasi/*` to catalog every refuted repair mechanism (`identity` lift, loop repair on disconnected components, zero-boundary-sum cycle confused with empty fiber, `s_n = dim H`, $S(2) \to S(3)$ open glyph gap, unanchored diagonal self-certification, boolean caller judge spoofing).
5. **`B5` Consolidated Losing-Ideas Registrar (`LOSING_IDEAS.md` & `losing_ideas.yaml`):** Compiles Team B's findings (`B1`–`B4`) into ONE deduplicated register grouping every losing idea by ID (`LOSS-001`..), category (`Mathematical Refutation`, `Tautological/Vacuous Gate`, `Architectural Conflict`, `Scope Overclaim`, `Uncompiled/Float Defect`), exact source file/line citation, the concrete winning replacement in `woland_swarm`, and the executable witness/counterexample showing why it lost.
6. **`B6` Winning Paper Lead Author (`paper.md`):** Authors the cohesive, mathematically exact paper detailing **only** the winning `woland_swarm` architecture: Terms, 5-seat blinded topology, 7-stage perimeter, 4-move witness-tower accounting, fiber quotient & gluing checks, thin Woland adapter seam, Lean 4 theorem statements, Python execution semantics, and explicit non-claims.
7. **`B7` Claim Ledger & Concordance Auditor (`paper_claim_ledger.{md,yaml}`, `paper_change_log.md`):** Audits every claim (`WS-01`..) in `paper.md` 1-to-1 against `lean4/*.lean` theorem names/axiom reports and `code/tests/*.py` test names; rejects any paper sentence stronger than its checked witness.
8. **`B8` Formalization & Axiom Honesty Red-Teamer:** Independently inspects `lean4/*.lean` for trivial theorems, unused premises, `Prop` vs `Type` mismatches, `sorry`, custom axioms, or hidden Mathlib imports; runs direct `lean` / `#print axioms` verification.
9. **`B9` Python Mutation & Bypass Red-Teamer:** Independently writes hostile test cases (`code/tests/test_adversarial_bypasses.py`) attempting to forge receipts, sneak floats into canonical hashes (`W-02`), auto-refund `OutcomeUnknown` dispatches, pass local green as joint green, or flip `authorized = True` via model output.
10. **`B10` Final Seal & Cleanup Gatekeeper (Team B Sign-Off):** Verifies `FILE_INVENTORY.tsv` completeness (`789` rows hashed), confirms all Claim Hygiene & `Terms` rules pass (`0` forbidden hype words, `0` prose `admission`), verifies `0` temp directories/artifacts remain, and authorizes the post-verification deletion of the `4` superseded source folders (or blocks deletion and reports exact blockers if any check is red).

---

## 4. Strict Execution Phases & Acceptance Criteria

Execute strictly in this order:
1. **Phase 1 — Source Survey & `FILE_INVENTORY.tsv` (`A1`, `B1`–`B4`):** Hash and classify all `789` files across the four source directories before changing a byte.
2. **Phase 2 — Adjudication Gate (`A2`, `B5`):** Freeze the Winning Architecture Decision Record vs. the complete `LOSING_IDEAS.md` / `losing_ideas.yaml` register (`C1`–`C7` all accounted for).
3. **Phase 3 — Build Lean 4 + Python + Paper (`A3`–`A9`, `B6`–`B7`):** Implement `lean4/*.lean`, `code/woland_swarm/*.py`, `code/tests/*.py`, `paper.md`, `paper_claim_ledger.{md,yaml}`, and `paper_change_log.md`.
4. **Phase 4 — Independent Red-Team & Verification (`A10`, `B8`, `B9`):** Run `lean` (`v4.33.0`, `-DwarningAsError=true`) + `#print axioms` on every Lean module, and `py -3.12 -m pytest -q` (both Team A and Team B hostile tests). Emit `verification_receipt.json`.
5. **Phase 5 — Seal Check & Source Cleanup (`B10`):** Confirm 100% green Lean, Python, Claim Hygiene, and `789`-file inventory checks; **only then** delete `experiments/anomalon/architecture_review`, `experiments/anomalon/swarm`, `experiments/qm_reasoner`, and `experiments/myasi`, leaving `woland_swarm/` as the single clean surviving folder (and updating any repo maps if inside scope).

Return a final concise report containing: (1) counts from `FILE_INVENTORY.tsv`, (2) the winning architecture summary, (3) count + top highlights from `LOSING_IDEAS.md`, (4) exact Lean 4 + pytest command outputs, and (5) the mandatory 4-part Claim Hygiene Summary. Do not push or merge without explicit user confirmation.
````
