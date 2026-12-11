# GAP-007 paper: update suggestions

**AuthorityEffect:** None. These are suggestions only; `fully_governed_and_auditable_agentic_ai_systems.md` was **not** edited. Where the paper's text and its Appendix A disagree, Appendix A still holds. Line numbers refer to the paper at v2.0.0 (PR #349's merge base `35b6e185`; the file is byte-identical at `cc4f3c4a`, where the raw adversarial run was taken).

**Sources:**
- the GAP-006 × GAP-007 integration (`code/governed_alpha/`);
- the 200-test adversarial pass (`docs/adversarial_review/ADVERSARIAL_REVIEW.md`; DEV-IDs below point there);
- the code fixes made in the same change;
- a read of the paper against the code.

---

## 0. The ten changes that matter most

| # | Where | Change | Why | Evidence |
|---|---|---|---|---|
| 1 | New §2.4 (after Stage 7, ≈L346) | Add "The Alpha Engine discipline inside the perimeter" with the phase-to-stage table in §1.1 below | The paper has no reference to GAP-006, yet the perimeter now runs through its proposal / evaluation / authorization separation, graded ledger, custody and gates | `code/governed_alpha/`; DEV-116…120 |
| 2 | §9 L1668–1676 | Record that **falsifiers 1, 3 and 4 fired** against the v2.0.0 code and were repaired here. Keep them in place as history (withdrawal-in-place discipline). Do not rewrite them. | (1) A commit mutated the tape with payloads that were never declared or admitted. (3) `LOCAL_GREEN_FOR_SCOPE` was granted on an empty tape, and self-requested by an LLM. (4) `remaining_budget` was editable without breaking the chain, and a recomputed chain verified. | DEV-026/027, DEV-101/102/104, DEV-071/074/079 |
| 3 | Title L13, Abstract L111, Conclusion L2347 | Scope "Fully Governed", "fully governed, fail-closed, and auditable" and "rigorous auditability, fail-closed safety, and tamper-evident execution" to the declared stages, or retitle. For example: "Governed and Auditable Agentic AI Perimeters: … (Stages 1–3 and 7 implemented; Stages 4–6 open)". | Appendix A already withdraws GOV-03 "strictly governed". Stages 4–6 have no code. | §3 below |
| 4 | L120, L326, L1468, L1558, L1674; ledger GOV-05 | "Tamper-evident" becomes "tamper-evident relative to an independently held head (length, hash), or to an HMAC key the proposer does not hold" | This is the GOV-05 retype (L2459). The fixed perimeter exposes `head()` and `verify_tape_integrity(expected_head=…)`; the bridge adds a keyed tape. Without either, a full recompute verifies. | DEV-071…073, 079, 084…090 |
| 5 | §8 L1480–1484, L1543, L1558, L1629, L1640 | Relabel "Regime C / 100% admission" as the **offline mock path**. Fix the Turn 07 budget (B = 100; the witness gate refused it and the budget gate was never exercised). Fix the G4 witness id and state that R∘E is not implemented. Remove "flawless". | The live `docs/solver_coupling_metrics.json` records 0/4 coupled admissions. Appendix C item 13 (L2679) claims these were corrected in place; they were not. | Appendix A 09; ledger |
| 6 | §5 L1024–1028 | "Theorem 4 (Perturbed Recovery Bound)" becomes **Conjecture 4**, and its "Proof" becomes "Proof sketch (not checked)" | `claim_ledger.yaml` types PO034-06 as CONJECTURE. Appendix A 06 says the same. | PO034-06 |
| 7 | §6 L1119, L1147–1148, L1155 | "We extend the AgentDojo benchmark" becomes "an in-package simulator modelled on AgentDojo's invoice scenario". Describe P1/P2/P3 as they are implemented. Drop "collapses to zero (im D ∩ ker Q = {0})" at k=1, which is not computed. | No AgentDojo import. P2 compares normalized IBANs, and P3 is a threshold rule, not `r = s − Π(s)` or `Φ(ω)`. | DEV-173…178; PO034-09 |
| 8 | New §8.4 | Add "Adversarial evaluation (200 tests)": the raw run (116/200 broke), the final run (0/200 broke on 3.14 and 3.12), the family table, and a link to the review. Type it as a **receipt on these bytes**, not a security proof. | The empirical section has no adversarial evaluation of the gates themselves. | ADVERSARIAL_REVIEW.md |
| 9 | Ledger (md and `claim_ledger.yaml`) | Add GOV-15…GOV-25 (§1.2), and add machine rows for **all** GOV-IDs to `claim_ledger.yaml` | The YAML has only PO034 rows, so `verify.py`'s evidence-name check never reaches a GOV claim. | §5 below |
| 10 | §2 Stage 1 L311; Stage 4 L334 | "strict AST schemas" becomes "a strict JSON grammar plus identifier and declaration checks". "{propext, Classical.choice, Quot.sound}" becomes the census `{propext, Quot.sound}` (`lean4/AXIOM_REPORT_CompositionalAssurance.txt`). | No AST exists (Appendix A 03). The census names no `Classical.choice`. | `canonical_json.py`; verify.py |

---

## 1. New material

### 1.1 Proposed §2.4: "The Alpha Engine discipline inside the perimeter"

Suggested opening paragraph: *The perimeter's stages are grouped by the three acts of the GAP-006 Alpha Engine: proposal may never change state, evaluation may never authorize, and authorization may never hide that it did (GAP-006 `DEFINITION.md`). The bridge `code/governed_alpha/` loads GAP-006's `alpha_engine` by file path and runs each stage inside exactly one act.*

| Alpha act (GAP-006) | Perimeter stage (GAP-007) | Implementation | Invariant enforced | Tests |
|---|---|---|---|---|
| Proposal | Prime −1 intake slot | `GovernedAlphaPipeline.propose` → `alpha_engine.engine.Proposal` | Recording a proposal changes no tape, budget, nonce or ledger state | DEV-120 |
| Evaluation | Stage 1 intake, Stage 2 declaration order, Stage 3 alphabet and cost grammar, witness recomputation | `evaluate` (pure; `_stage_*` functions) | Typed verdict from a closed enum; no key, no mutation; solver witnesses recomputed from graph and defect, never trusted by ID | DEV-014…025, 036…047, 064…067, 119, 194 |
| Authorization | Stage 3/4 commit (letter I) | `authorize` + `Authorizer.grant` + `BridgeLicense` | Re-evaluates. The license is an HMAC over (granter, evaluation digest, scope, nonce), single-use, from a registered granter; the evaluation digest covers the run nonce, so a license does not carry over to another run; Λ needs scope `lift`; a denial leaves the tape, budget, spent nonces and commits unchanged (it is logged, bounded, outside the receipt) | DEV-037, 068…070, 110…118 |
| Integration receipt | DDA I, tape | `AnchoredTape`, `receipt()`, `replay()` | Every field hashed; per-run root bound to custody; optional HMAC; replay reproduces the receipt byte for byte | DEV-084…100, 197 |
| Custody | (new) | `alpha_engine.custody.CustodyChain` pins, rooted at `F004_papers`, over the bridge, the perimeter, the PO-002 gluing check, the Woland DDA solvers and the `alpha_engine` sources | Replay and promotion refuse on drift of any pinned source | DEV-090, 198 |
| Gates | (new) | `alpha_engine.gates` with **live** injections | Each stage's injection is run, not self-reported; disabling a stage fails certification | DEV-199 |
| Promotion | Stage 7 | `promote` → `alpha_engine.ledger.Ledger` | `LOCAL_GREEN_FOR_SCOPE` needs at least one licensed commit, a verified tape (REPRESENTATION), replay equality (DERIVATION) and **no witnessed negative gluing defect** (PO-002). Every other target is left to a human. | DEV-105…109 |

Also add one sentence tying PO-002 to Stage 7: *a local all-green dashboard does not license promotion; a witnessed NGD sample (local green, global red) blocks `LOCAL_GREEN_FOR_SCOPE` (Proposition 6.1 / PO034-02 made operational).*

### 1.2 Proposed ledger rows (typed; none is PROVED)

| ID | Statement | Type | Evidence names |
|---|---|---|---|
| GOV-15 | Recording a proposal changes no perimeter state | EXACT-COMPUTED (test receipt) | `GovernedAlphaPipeline.propose`; DEV-120 |
| GOV-16 | Evaluation is pure and holds no signing key | EXACT-COMPUTED | `GovernedAlphaPipeline.evaluate`; DEV-119, DEV-116 |
| GOV-17 | A commit needs a single-use license bound to one evaluation digest, one scope and one registered granter | EXACT-COMPUTED; security conditional on HMAC-SHA256 and key secrecy | `BridgeLicense`, `Authorizer`; DEV-110…115, 117 |
| GOV-18 | Solver witnesses are recomputed from validated graph and defect inputs; the 48-bit display id is not a binding | EXACT-COMPUTED | `solver_witness`, `DDASolverReceipt.witness_digest`; DEV-186…191, 194 |
| GOV-19 | Perimeter admission is bound to producer, locus, witness and payload digest, and spent by one commit | EXACT-COMPUTED | `GovernedSwarmPerimeter.intake_check/commit_dda_step`; DEV-026, 027, 048 |
| GOV-20 | Each step spends an exact rational ε with 0 < ε ≤ 10⁶ and denominator ≤ 10⁶ | EXACT-COMPUTED (implements the Stage 6 fuel law only) | `parse_step_cost`; DEV-051…067 |
| GOV-21 | Committed letters lie in {E,R,C,I,Λ,D,M,T}; proposers may request only E/R/C/D; Λ needs a lift license; I/M/T are system-emitted | EXACT-COMPUTED | `DDA_ALPHABET`, `PROPOSER_LETTERS`; DEV-081…083, 114, 115 |
| GOV-22 | Tape verification detects truncation and full rewrites **given** an independently held head, or an HMAC key the forger lacks | CONDITIONAL (held head or key) | `verify_tape_integrity`, `verify_entries`; DEV-071…090 |
| GOV-23 | A receipt replays to itself byte for byte; any edit to commits, compositions, head, budget or pinned sources refuses | EXACT-COMPUTED | `GovernedAlphaPipeline.replay`; DEV-097…100, 198 |
| GOV-24 | `LOCAL_GREEN_FOR_SCOPE` needs a verified non-empty tape and replay evidence, and is blocked by any witnessed NGD | EXACT-COMPUTED (Stage 7, scoped) | `promote`, `attempt_promotion`; DEV-101…109 |
| GOV-25 | Gate certification runs each stage's injection live; a disabled stage fails certification | EXACT-COMPUTED | `certify_gates`; DEV-199 |

### 1.3 Cross-paper dependency note (§1 or README)

State that GAP-007 now depends on GAP-006 `alpha_engine` (loaded by file path from `../006_the_alpha_engine_replayable_harness`), and on Woland DDA-002/003 through `dda_solver_tool.py`. GOV-OBL-06 claimed the Woland dependency was declared in the README; it was not. This change adds both dependencies to the README, and the paper should say the same.

---

## 2. Stage-by-stage wording against the code (§2, L306–346)

| Stage | Paper says | Code after this change | Suggested wording / type |
|---|---|---|---|
| 1 Intake | "parses … against strict AST schemas" (L311) | Strict JSON (no duplicate keys, NaN or floats; one object; bounded size and depth), identifier grammar, exact `status`/`authority_effect` strings, registered locus, witness bound to locus (and to payload for solver witnesses) | "parses proposals against a strict JSON grammar". EXACT-COMPUTED. Withdraw "AST" in place (Appendix A). |
| 2 Declaration | "must follow the 7-step local declaration order" (L313–315) | Now enforced: exact ordered keys, non-blank printable values, declared witness = alleged witness | Keep, and cite DEV-029…031, 032, 043…045 |
| 3 DDA alphabet | "mapped strictly to the 8-letter operational alphabet" (L319) | Now enforced at the perimeter; proposer letters restricted in the runner and the bridge | Keep "strictly" only with its scope: "enforced at commit (`DDA_ALPHABET`)" |
| 3 R | "δ¹R ≠ 0" (L321) | Unchanged. The EDITOR NOTE at L323 withdraws it. | Apply the withdrawal in place: replace the clause as Appendix A says |
| 3 R solver | (implied Φ₁) | The Woland `ResidualProjector` is a single-cycle **mean** (ℓ²) projection; the ℓ¹ optimum on a cycle is a median | Say so wherever R is described as Φ₁ (§7) |
| 4 Dual oracles | Lean and exact-solver oracles check every proposal (L331–336) | No code path calls Lean. The only oracle is DDA witness recomputation in the bridge. | Type as OPEN/DESIGN. Keep the solver-recompute sentence as EXACT-COMPUTED. |
| 5 Anti-skill bank | Every proposal is scanned (L338–339) | No code | OPEN |
| 6 Continuation | Fuel, monotone defect drop, loop detection (L341–344) | Fuel ε > 0 enforced (GOV-20); the other two are absent | Split: fuel EXACT-COMPUTED, the rest OPEN (Appendix A GOV-06) |
| 7 Human firewall | `LOCAL_GREEN_FOR_SCOPE` at termination (L346–347) | Requires a verified non-empty tape (perimeter), plus replay and no NGD (bridge); proposer-initiated promotion is always blocked | Add the preconditions, and cite GOV-24 |

---

## 3. Restricted words and overclaims (CLAUDE.md list plus comparable words)

| Line | Text | Suggestion |
|---|---|---|
| 13, 95, 111 | "Fully Governed", "fully governed, fail-closed, and auditable" | Scope to the implemented stages (item 0.3) |
| 120 | "demonstrate tamper-evident replayability" | Scope to a held head or key (GOV-22) |
| 259 | "absolute separation of roles" | "enforced separation of proposal, evaluation and authorization (§2.4)" |
| 342 | "strictly positive budget ε > 0" | Now true (GOV-20); cite DEV-051…052 |
| 357 | "free path category of receipts (HC.1)" | Imported. Add a pointer, or mark it CONDITIONAL-IMPORTED. "free" is a restricted word. |
| 358 | "descend uniquely if and only if" | Add the D1–D3 pointer, or mark it CONDITIONAL |
| 388 | "genuine auditability … must employ designated extra observation probes" | A necessity claim with no proof. Make it conditional ("under the PO-002 dashboard model, a factorizing dashboard cannot…"). |
| 976 | "insurmountable" | INFORMAL (Appendix A 06) |
| 981 | "force genuine defect-freeness … if and only if" | Keep; it is PO034-05 (Lean `master_soundness_criterion`). Say "for the declared linear model". |
| 1109 | "anytime-valid confidence envelope" | Azuma as implemented is a fixed-horizon bound over T steps. It now checks its own bounded-increment premise (DEV-183/184). Replace "anytime-valid" or cite a time-uniform bound. |
| 1182 | "if and only if interface residuals vanish, carrier …" | INFORMAL: a three-part conjunction with no single proof (Appendix A 07) |
| 1414 | "(I, Φ, R) is canonical" | Already scoped ("stable, not true"); note N-24 (φ^opt depends on the solver). "canonical" is restricted. |
| 1468, 1558 | "100% SHA-256 hash-chain validity" | Add: "against the v2.0.0 verifier, whose root was a public constant and which left `remaining_budget` unhashed" (DEV-074, 079) |
| 1640 | "flawless auditability" | Delete (Appendix A 09) |
| 2347 | "rigorous auditability, fail-closed safety, and tamper-evident execution" | Scope as in 0.3 and 0.4 |
| `audit_probes.py` docstring | "Proves 100% trace separation" | Already changed in code to "exhibits separation … on the in-package synthetic paired traces". Mirror this in §6 L1155. |

---

## 4. Errata and stale references

- **L81–101:** a second, stale v1.0.0 front block (date 2026-09-21) sits inside "Source Abstracts". Either keep it and label it as custody text, or drop it.
- **L1423:** broken heading `### \mathcal C(s;G,\mathcal M)`; render it as `### 𝒞(s; G, 𝓜)` (N-52 in Appendix B).
- **L1048–1056:** the census paragraph lists the old 7-declaration set; the committed census covers 24 CompositionalAssurance declarations (GOV-OBL-02 discharged).
- **L1077:** A6 says "YES (rank computation)", but `dynamic_monitorability_assessment` returns `NOT_CHECKED_BY_THIS_FUNCTION`. Align the table with the code.
- **L1543:** Turn 07 budget B = 99 → 100, and the refusal was from the witness gate.
- **L1629:** the G4 witness should be `…C985A1B000F1` (Appendix A 09); add "R∘E not implemented; Operation R now receives only the on-cycle defects".
- **L2394–2406:** 13 `omega_engine/research/published/...` paths do not exist. Appendix C item 14 says they were repointed; they were not.
- **L355:** `genesis_hott_hct_qm_comparisons` is not found in the repository.
- **L1729–1731, L1749:** "Canonical Implementation Home … 002_projection_residuals_ai_governance" and `034_compositional_assurance_ai_agents/` no longer exist. Point to this package and to custody commit `4435cbc0`.
- **L2679 (Appendix C item 13)** says `docs/solver_coupling_report.md` was "corrected in place with a change-log entry". It was not (the `89D1…` witness, B = 99 and "flawless" remain), and there is no change-log entry. Either do the correction or withdraw the item in place.
- **Ledger md L5:** says source ledgers live under `docs/provenance/<SourceKey>/`, but there is no PO-034 directory.
- **Appendix A 04:** says "36-test suite". The package now has 274 tests (49 + 200 adversarial + 25 bridge unit tests), and `verify.py` `MIN_TESTS = 274`.

---

## 5. Ledger, verifier and package hygiene

- **`claim_ledger.yaml`:** add rows for GOV-01…GOV-25 with evidence names that resolve (the Python names in §1.2 exist). Until then the verifier's evidence check covers only PO034-01…10.
- **`verify.py`:**
  - `check_source_id_coverage` is satisfied by the single string "PO034-01…10". Replace it with the alias-map bijection once `claim_alias_map.yaml` exists, as its docstring already says.
  - The coverage floor now covers `governed_swarm_engine`, `canonical_json` and `governed_alpha` as well as `comp_assurance`/`dashboard_blindness`, still at 95%. Measured: 97%.
- **README:** this change adds the GAP-006 and Woland dependencies and the adversarial-suite command. The stratification table still needs GOV-15…25 (Constructive/EXACT-COMPUTED: 15–21, 23–25; Conditional: 22).
- **Change log:** v2.1.0 records the code changes of this pass. The paper text keeps v2.0.0 until the typing pass applies Appendices A/B and the edits above.

---

## 6. Suggestions for other papers (not GAP-007 text)

- **GAP-006:**
  - The ledger rows AE-GATES, AE-INJECT, AE-CUSTODY, AE-LICENSE, AE-TARGET-CLASS and AE-DCNF should record the hardening. The receipts stay byte-identical.
  - `code/` (X303/X310) does not import; its package name also shadows stdlib `code`.
  - `engine/.env` holds provider API keys (untracked, but it would be swept into a zip).
  - `engine/src/jsonfmt.rs` diverges from Python on non-ASCII text and on `\b`/`\f`.
  - DEFINITION.md :151 says verify.py checks the Lean axiom census; it does not.
- **Woland DDA-002/003:**
  - Move the boundary validation (off-graph and reversed keys, non-cycles, exact values) into the solvers.
  - Document that `ResidualProjector` is an ℓ² mean projection, not Φ₁.
