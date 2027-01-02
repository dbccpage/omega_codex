# Anomalon — Sovereign Review and Adversarial Verification Standard (Version 0.1.0)

**Deliverable:** `REVIEWING.md`  
**Version:** `0.1.0`  
**AuthorityEffect:** `None`  
**Target review capability:** `L4`  
**Minimum operational review standard:** `L4D`  
**Companion document:** [`SCORING.md`](SCORING.md) (Version `2.0.0`, unmodified)  
**Normative keywords:** `MUST`, `MUST NOT`, `SHOULD`, `MAY` (interpreted as in RFC 2119 / BCP 14 requirements language).

---

## 1. Objective and Scope

[`SCORING.md`](SCORING.md) evaluates the capability and engineering quality of software and formal mathematical artifacts. This document, `REVIEWING.md`, is its companion standard. It evaluates the capability and engineering quality of:

1. Code reviews.
2. Mathematical reviews.
3. Architectural reviews.
4. Test suites.
5. Verification harnesses.
6. Adversarial testing campaigns.
7. Formal proof audits.
8. Cross-language composition audits.
9. Scientific claim and evidence reviews.
10. Reviews of other reviews (meta-reviews).

This standard applies across Anomalon, including the Omega Engine, Atlas, DAG, Aleph IR, Symbol Game, Woland, Nano Engine, mathematical research programs, and all associated applications.

- The **ordinary target** for substantive Anomalon review work is capability level **`L4`**.
- The **minimum operational review standard** for gate-bearing Anomalon reviews is **`L4D`** (when all five review gates are assessed; incomplete reviews report `null` as defined in Section 6).
- **`L5`** is an exceptional designation requiring foundational, mechanically established adequacy of both the implementation and its verification system. Reviewers and adjudicators **MUST NOT** award `L5` for complexity, verbosity, ambition, or specialized terminology.

> **Governing Principle:** The purpose of review is not to approve work, reject work, maximize findings, or maximize scores. The purpose of review is to discover what has actually been established, identify what remains obstructed, and prevent unsupported claims from acquiring authority. Remove the obstruction. Otherwise, build the structure required to expose it.

---

## 2. Foundational Principles

This standard preserves ten foundational principles from [`SCORING.md`](SCORING.md) and derives review-specific requirements from each rather than renaming implementation gates:

| # | Principle from `SCORING.md` | Review-Specific Requirement |
|---|---|---|
| 1 | Two-axis independence | Review capability (`L1`–`L5`) and review engineering quality (`E`–`A+`) are independent. A review of an `L1` utility **MAY** demonstrate `L4` capability; an `L5` implementation **MAY** receive an `L2` review. |
| 2 | Fail-closed weakest-link grading | For a fully assessed review or verification system, the composite grade is $\min(G_1, G_2, G_3, G_4, G_5)$. A decisive failure in one gate cannot be averaged away by strong prose in another. |
| 3 | Five sovereign component gates | Every review and verification system is evaluated across five review-specific gates: evidence custody/authority, semantic/adversarial reasoning, failure boundaries/trusted verification, adequacy/mutation accounting, and structure/operational cost. |
| 4 | Explicit computational profiles | The computational profile (`Exact`, `Quantized`, `Numerical`, `Symbolic/Formal`, `Non-Numeric`) **MUST** be pinned before review begins and **MUST NOT** be weakened post-failure to dismiss a finding. |
| 5 | Demonstrated failure vs. missing evidence | Unrun tests, unavailable sources, and stale receipts are `UNASSESSED` (`null`), not automatically `E`. Conversely, an established counterexample or `E`-level failure **MUST** remain visible even when another gate is unassessed. |
| 6 | Honest mutation accounting | Mutation outcomes are tracked across all seven states (generated, killed, survived, demonstrably equivalent, invalid, inconclusive, unrun) with balanced accounting and conservative ratio $R$. |
| 7 | Cross-language composition invariants | Locally valid components do not yield a globally valid pipeline without explicit compatibility conditions across representations, numeric profiles, domains, errors, authority, resources, and evidence. |
| 8 | Machine-readable evaluation records | Every formal scoring record conforms to `ReviewScoringRecordV0` (Section 15) and satisfies semantic validation beyond JSON Schema syntax. |
| 9 | Explicit authority ceilings | This standard carries `AuthorityEffect: None`. A passing review, digest, or score token does not confer mathematical truth, deployment authorization, or merge authority outside its declared scope. |
| 10 | Reproducible evidence | Claims of inspection, execution, compilation, testing, or replay **MUST** bind to pinned revisions, tool commands, versions, inputs, outputs, and exit statuses. |

**Artifact complexity rule (`RULE_REV_001`):** Reviewers **MUST NOT** infer the capability level of a review from the complexity of the reviewed artifact, nor infer the quality of an implementation from the quality of its review.

---

## 3. Independent Assessment Axes

Every evaluation under this standard distinguishes **three independently assessed subjects**:

| Subject | Governing Standard | What Is Evaluated |
|---|---|---|
| **Implementation** (`implementation_assessment`) | [`SCORING.md`](SCORING.md) | The software, schema, script, or formal proof artifact itself. |
| **Verification system** (`verification_system_assessment`) | `REVIEWING.md` | The tests, oracles, property generators, harnesses, mutation campaigns, certificate checkers, and proof-audit scripts. |
| **Review artifact** (`review_assessment`) | `REVIEWING.md` | The review itself: scope, reconstructed contracts, findings, counterexamples, evidence custody, adjudication, and disposition. |

Each subject **MUST** receive its own:

- `capability_level` (`L1`–`L5`, or `null` if unassessed/not applicable).
- `gates` (`G1`–`G5`, each `E`–`A+` or `null`).
- `composite_grade` (`E`–`A+` or `null`).
- `score_token` (`L<1-5><grade>` or `null`).
- `grade_ceiling` (`E`–`A+` or `null`).
- `established_failure_ceiling` (`E` or `null`, recording any known `E`-level failure even if the assessment is incomplete).

**Non-inference rule (`RULE_REV_002`):** An evaluator **MUST NOT** infer any score or grade for one subject from another. All four of the following combinations are valid and expected in practice:

- A correct implementation with a defective test suite (e.g., Implementation `L4A`, Verification System `L2E`).
- A defective implementation with an exemplary review (e.g., Implementation `L4E`, Review `L4A`).
- A broad test suite with an incorrect oracle (e.g., high line coverage, Verification System `L3E` at G2).
- A review that spots one genuine critical defect while omitting most of the surface (e.g., finding severity `P0`, Review `L2D` at G1/G4).

---

## 4. Review Capability Levels (`L1`–`L5`)

Capability levels classify **what kind of review or verification work was actually performed and evidenced**, independent of how cleanly it was executed (the grade).

### 4.1 `L1` — Superficial Inspection and Smoke Verification

- **Required observable capabilities:** Syntax or formatting inspection, literal assertions, basic compilation/import checks, or single happy-path smoke checks.
- **Minimum evidence:** Named artifact and at least one executed syntax/build/smoke command or line-level inspection note.
- **Disqualifying conditions for claiming higher than `L1`:** No contract reconstruction beyond comments; no negative controls; no domain invariant checking; assertions check only existence or `true`.
- **Representative examples:** Checking that Python parses with `py_compile`, verifying a Markdown link resolves, reading a diff for typos, running a single hardcoded example expecting non-empty output.
- **Distinction from `L2`:** `L1` checks surface well-formedness or one smoke path. `L2` checks local behavioral expectations against a function/module specification and standard regression cases.

### 4.2 `L2` — Conventional Local Review and Standard Testing

- **Required observable capabilities:** Line-by-line local implementation review, conventional unit tests covering nominal cases and standard edge cases (empty, zero, null), standard regression checking, and basic error-path inspection.
- **Minimum evidence:** Pinned diff/file scope, identified nominal and basic edge cases, executed unit tests (or explicit `UNASSESSED` notice), and local finding references with line spans.
- **Disqualifying conditions for claiming higher than `L2`:** No domain-specific mathematical or algebraic invariant analysis; no property-based or exhaustive finite checks; no meaningful negative controls proving the check fails on defective input.
- **Representative examples:** Standard senior-engineer PR review checking loops, error handling, readability, and unit tests for a CRUD handler or helper function.
- **Distinction from `L3`:** `L2` verifies conventional local correctness. `L3` derives domain-specific invariants, checks mathematical/numeric assumptions, runs property-based or finite-domain tests, and includes non-trivial negative controls.

### 4.3 `L3` — Domain-Specific Invariant and Negative-Control Review

- **Required observable capabilities:** Explicit domain invariant analysis, mathematical statement inspection, property-based testing or bounded exhaustive search, targeted negative controls (valid rejection of malformed inputs), and verification of failure/error variants.
- **Minimum evidence:** Statement of declared computational profile and domain invariants, concrete negative-control executions showing rejection, property/boundary test receipts (or mathematical proof check output), and separation of observed defects from unassessed items.
- **Disqualifying conditions for claiming higher than `L3`:** Accepts comments/docs as the contract without independent reconstruction; lacks adversarial composition testing across boundaries; no counterexample attempts against both the implementation and the verification oracle; no mutation accounting or equivalent fault-sensitivity challenge.
- **Representative examples:** Auditing a rational matrix routine for float leakage, writing Hypothesis/proptest properties for round-trip encoding, verifying a Lean theorem's `Print Axioms` output and checking hypotheses against the stated claim.
- **Distinction from `L4`:** `L3` tests the declared domain invariants inside a single component or model. `L4` independently reconstructs the contract, attacks the implementation, the verification system, and its own findings adversarially, inspects composition and lifecycle boundaries, constructs valid counterexamples, audits evidence custody, and accounts for mutation sensitivity.

### 4.4 `L4` — Adversarial Contract Reconstruction and Sovereign Review

- **Required observable capabilities:**
  1. Independent reconstruction of the contract (preconditions, postconditions, invariants, quantifiers, domain restrictions, failure modes, authority boundaries) from requirements and behavior rather than trusting names or comments.
  2. Adversarial attack on the **implementation**: valid counterexamples, boundary exhaustion where feasible, public construction and deserialization bypass checks, lifecycle/concurrency/resource/budget analysis, and cross-boundary composition checks.
  3. Adversarial attack on the **verification system**: oracle independence audit, false-pass checks, negative controls against malformed evidence, and honest mutation accounting (or justified equivalence/exhaustion substitute when mutation does not apply to a pure formal proof).
  4. Adversarial attack on the **review itself**: every material finding checked for hypothesis satisfaction, reachability, intent, and non-regression before adjudication.
  5. Complete evidence custody distinguishing author-reported, source-established, checked, proved, and unassessed claims.
- **Minimum evidence:** Complete Phase A–F record (Section 8), pinned base/head revisions and hashes, resolved evidence receipts, at least one concrete adversarial challenge or counterexample attempt targeting each material invariant, mutation accounting ledger (or formal adequacy record for pure proofs), and explicit adjudication of survived/withdrawn findings.
- **Disqualifying conditions:**
  - Producing a large checklist or speculative findings (e.g., 100 unvalidated comments) without establishing validity (`RULE_REV_003`).
  - Treating author-reported results as independently reproduced.
  - Attacking the wrong specification (counterexample violates claim hypotheses).
  - Skipping verification-system attack (assuming green tests are adequate).
  - Omitting composition, construction, or deserialization paths when reachable.
- **Representative examples:** Reviewing a Rust certifier by independently reconstructing its exact rational contract, testing `serde::Deserialize` bypasses and `overflow-checks` release behavior, running a balanced `cargo-mutants` campaign and catching a surviving critical mutant, and verifying that an error finding survives self-attack before adjudicating `L4C` or `L4A`.
- **Distinction from `L5`:** `L4` demonstrates rigorous, adversarial, evidence-audited human/automated review within finite/declared bounds. `L5` requires foundational, mechanically checked adequacy of both the implementation and the verification system itself.

### 4.5 `L5` — Foundational, Proof-Carrying Verification Architecture

- **Required observable capabilities:** Mechanically established adequacy of the implementation *and* its verification system, proof-carrying review artifacts where trust assumptions are minimal and machine-checked, verified correspondence between formal specification and executable/extracted artifact, and mechanized checks that the review's own certificate/verdict generator rejects invalid or incomplete evidence.
- **Minimum evidence:** Independent kernel replay (e.g., Lean/Coq with minimal standard axioms and external checker), formally proved soundness/completeness or exact correspondence theorem for the verifier relative to the target specification, reproducible build attestation, and verified negative controls against forged/corrupted certificates.
- **Disqualifying conditions:** Any unverified trust leap between formal statement and deployed code; any unproved reliance on informal narrative; any `sorry`/`Admitted`/placeholder axiom; any unaudited FFI/extraction boundary; any attempt to claim `L5` solely from project ambition, codebase size, or checklist length.
- **Representative examples:** A proof-carrying certificate checker whose soundness theorem is checked by two independent kernels over standard axioms, with a verified refinement proof connecting the executable checker to the specification and a mechanically audited test/mutation/evidence harness.

**Anti-inflation rule (`RULE_REV_003`):** Speculative volume never raises capability. A review listing 100 unverified worries **MUST NOT** be rated above `L1` or `L2` solely for length or tone.

---

## 5. The Five Sovereign Review Gates

Each gate grades a review artifact or verification system on the strict ordinal scale `E < D < C < B < A < A+`. There are no intermediate grades (`B+`, `A-`). Unassessed required gates receive `null`.

### 5.1 Gate 1 — Evidence Custody, Claim Coverage and Authority (`G1`)

Evaluates: exact identification of the reviewed artifact and revision; review scope and exclusions; base and head revisions for PRs; provenance of evidence; completeness of claim-to-evidence mapping; resolution of evidence references; distinction between author-reported and independently reproduced results; tool execution receipts; historical vs. current artifact identity; authority boundaries; and explicit disclosure of unavailable source material.

**Custody rules:**
- `RULE_REV_004`: A reviewer **MUST NOT** claim to have inspected, executed, verified, compiled, or reproduced an artifact or check without an evidence reference showing the activity occurred.
- `RULE_REV_005`: A cryptographic digest establishes byte identity relative to encoded content. It **MUST NOT** be cited as establishing mathematical truth, semantic equivalence, or execution authenticity.

| Grade | G1 Invariants (Evidence Custody, Claim Coverage and Authority) |
|---|---|
| **E** | Fabricates or misrepresents inspection/execution; cites a digest as proof of mathematical truth; omits or confuses base/head revision for a material finding; hides known unavailable evidence; claims authority not conferred (`AuthorityEffect` violation). |
| **D** | Identifies artifact loosely (e.g., branch name only, no commit SHA/hash); conflates author-reported and reproduced results in prose; partial claim-to-evidence map; omits declared exclusions or computational profile. |
| **C** | Pins artifact path, revision (base and head for PRs), and computational profile; explicitly marks `AuthorityEffect: None`; separates author-reported from reproduced results; discloses unavailable source material; maps core claims to citations. |
| **B** | Full content hashes (SHA-256) for reviewed artifacts; complete claim-to-evidence mapping across the declared scope; every cited receipt resolves with command, tool version, working directory, inputs, and exit status; historical vs. current identity kept distinct. |
| **A** | Complete bidirectional trace between claims, findings, rules, and resolved receipts; zero unresolved or stale evidence references; explicit exclusion list with justification; independent verification of source revision matching the reviewed diff. |
| **A+** | All **A** requirements, plus cryptographically bound, independently replayable evidence bundle with cross-environment attestation and zero-drift correspondence between artifact hashes and evaluated receipts. |

### 5.2 Gate 2 — Semantic Correctness and Adversarial Reasoning (`G2`)

Evaluates: correctness of reviewer reasoning; independent reconstruction of mathematical claims; validity of counterexamples; correctness of test oracles; explicit assumptions and quantifiers; domain restrictions; numeric discipline; boundary conditions; necessity vs. sufficiency; local vs. global correctness; witness existence vs. completeness; conditional vs. unconditional results; exact vs. numerical verification; and correct identification of genuine defects.

**Reasoning rules:**
- `RULE_REV_006`: Every counterexample **MUST** satisfy all hypotheses of the claim it purports to refute. A witness violating a hypothesis is an invalid finding (`REFUTED`), not a defect in the claim.
- `RULE_REV_007`: Reviewers **MUST** attack their own findings before adjudicating them (Phase E). Attacking a misunderstood specification invalidates the finding.

| Grade | G2 Invariants (Semantic Correctness and Adversarial Reasoning) |
|---|---|
| **E** | Material finding rests on a false mathematical statement, reversed quantifier, or hypothesis-violating counterexample; test oracle is tautological (`assert x == x`) or encodes an incorrect expected value as passing; misstates conditional theorem as unconditional; fails to detect an obvious semantic error inside reviewed core claim. |
| **D** | Reasoning is locally plausible but misses explicit assumptions, domain restrictions, or boundary conditions; accepts documentation/comments as specification without independent reconstruction; treats witness existence as completeness/uniqueness; weak self-critique of findings. |
| **C** | Independently states preconditions, postconditions, quantifiers, and domain restrictions for the reviewed core claim; valid counterexamples (if any); correct distinction between exact and numerical verification; no invalid oracle in core tests. |
| **B** | Correctly distinguishes necessity vs. sufficiency, local vs. global correctness, and conditional vs. unconditional force; independently reconstructs mathematical claims and expected values; material findings attacked for reachability and intent. |
| **A** | Thorough adversarial reasoning covering degenerate cases, algebraic boundaries, representation loss, and hidden hypotheses; every adjudicated finding survives explicit self-attack with documented refutation attempts; independent basis verified for all critical oracles. |
| **A+** | All **A** requirements, plus machine-checked correspondence between the reviewer's reconstructed specification/counterexample and the target claim under a minimal formal kernel, leaving zero informal semantic leaps. |

### 5.3 Gate 3 — Failure Boundaries and Trusted Verification (`G3`)

Evaluates: public construction paths; deserialization; invalid inputs; exception and panic boundaries; cancellation and timeout behavior; resource ownership; budget conservation; partial execution; transactional integrity; persistence failures; concurrent execution; fail-open vs. fail-closed behavior; verification harness failure; authority escalation; evidence tampering; and trusted computation boundaries.

**Boundary rules:**
- `RULE_REV_008`: A review **MUST** inspect not only the preferred execution path, but every materially distinct path through which the declared invariant can be violated (direct constructors, deserialization, FFI, error branches, recovery, concurrency, and budget limits).
- `RULE_REV_009`: A verifier, test harness, or gate that accepts malformed, incomplete, stale, or forged evidence is itself a defective implementation (`G3 = E` for the verification system).

| Grade | G3 Invariants (Failure Boundaries and Trusted Verification) |
|---|---|
| **E** | Verification system fails open (accepts malformed/forged/stale evidence, swallows runner failures as pass, or ignores `sorry`/`Admitted`); review misses or endorses a reachable authority escalation, budget bypass, or panic/UB boundary violation on a reviewed critical path. |
| **D** | Reviews only the nominal happy path; omits deserialization, alternate construction, cancellation, or persistence-failure paths; trusts harness/checker exit code without inspecting timeout/crash semantics or trust boundary. |
| **C** | Inspects primary public entry points, invalid inputs, error/exception boundaries, and fail-closed behavior; discloses trust assumptions of the verifier/checker; checks budget and timeout limits where applicable. |
| **B** | Audits all materially distinct construction and deserialization paths; checks cancellation, resource disposal, partial execution, transactional recovery, and concurrency hazards relevant to scope; negative controls confirm verifier rejects malformed inputs. |
| **A** | Exhaustively enumerates and tests trust-boundary transitions, evidence-tampering cases, harness-failure behavior, and authority-escalation paths; zero fail-open branches found in the verification path; residual risks explicitly bounded. |
| **A+** | All **A** requirements, plus mechanically verified fail-closed enforcement and trust-boundary isolation (e.g., independent kernel/checker replay in a sandboxed environment with verified rejection of tampered proof/evidence inputs). |

### 5.4 Gate 4 — Verification Adequacy, Independence and Mutation Accounting (`G4`)

Evaluates: requirement-to-test correspondence; positive and negative controls; independent oracles; boundary coverage; property-based testing; exhaustive finite testing; integration testing; differential testing; metamorphic testing; mutation testing; formal proof validation; independent replay; detection of critical semantic faults; coverage of known defects; and verification of the verification harness.

**Test-status distinction (`RULE_REV_010`):** Records **MUST** distinguish all nine test states and **MUST NOT** conflate adjacent states:

1. `proposed` (described, not written)
2. `implemented` (written, not necessarily discoverable)
3. `discovered` (collected by the runner)
4. `executed` (actually run to completion or failure)
5. `passed` (executed and met assertion)
6. `failed` (executed and failed assertion/error)
7. `skipped` (collected but intentionally bypassed)
8. `inconclusive` (timed out, crashed runner, or unattributed failure)
9. `independently_reproduced` (re-executed by an independent reviewer/environment from pinned inputs)

A proposed test is not an executed test. A reported passing test is not an independently reproduced passing test. A passing test suite is not necessarily an adequate test suite.

| Grade | G4 Invariants (Verification Adequacy, Independence and Mutation Accounting) |
|---|---|
| **E** | No applicable verification exists for a claimed passing result; suite is purely tautological or fails to detect a known defect; fabricated/concealed mutation or timeout accounting; critical semantic mutant survives without disclosure; `R < 0.50` on an eligible non-empty campaign (or falsified `100%` on empty campaign). |
| **D** | Nominal happy-path coverage only; lacks negative controls or independent oracle; mutation ratio `0.50 <= R < 0.70` (split explicitly in Section 11: `0.50 <= R < 0.60` vs. `0.60 <= R < 0.70` both cap at `D`, with `0.60 <= R < 0.70` flagged as marginal-D rather than unclassified); proposed vs. executed status blurred in prose. |
| **C** | Requirement-to-test map for core requirements; positive and negative controls present; executed tests cleanly distinguished from proposed/skipped; mutation ratio `0.70 <= R < 0.85` with balanced ledger; zero surviving critical mutants. |
| **B** | Comprehensive boundary, error, and integration coverage; property-based or exhaustive finite tests on small domains; differential or metamorphic checks where applicable; mutation ratio `0.85 <= R < 0.95` with balanced ledger; zero surviving critical mutants; verification harness itself checked with negative controls. |
| **A** | Substantive adversarial challenge against all declared failure classes; independent oracle basis verified; mutation ratio `0.95 <= R < 1.00` (or `R = 1.00` without independent replay) with zero surviving critical mutants and complete exclusion justifications; independent reproduction of key results. |
| **A+** | All **A** requirements, plus independent replay under an alternate harness/checker/environment, a second targeted challenge for previously identified blind spots, and `R = 1.00` with zero unresolved outcomes across all eligible mutants (or complete formal adequacy proof for pure theorem artifacts). |

*Note on empty mutation campaigns and pure formal proofs:* When the eligible mutation denominator is `0`, `conservative_ratio` **MUST** be `null` (never `1.0`). An empty mutation campaign does not automatically earn `A+` or `E`; G4 is graded on the applicable adequacy evidence (e.g., exhaustive finite verification or independent formal proof check) and the empty campaign is disclosed explicitly.

### 5.5 Gate 5 — Review Structure, Completeness and Operational Cost (`G5`)

Evaluates: review organization; precision of findings; severity calibration; actionability; duplication; coverage of material changes; prioritization; reproducibility; computational cost; reviewer time; unnecessary infrastructure; unnecessary model expenditure; scope discipline; and regression risk introduced by proposed repairs.

**Concision rule (`RULE_REV_011`):** A review that decisively identifies a one-line defect with a valid counterexample and exact regression obligation **SHOULD** outscore a sprawling, speculative architectural critique of comparable scope. Do not reward unnecessary infrastructure, model calls, or churn.

| Grade | G5 Invariants (Review Structure, Completeness and Operational Cost) |
|---|---|
| **E** | Unusable, contradictory, or unnavigable output; material findings buried without location, claim, or action; gross scope hijacking; proposed repair introduces a known severe regression or unbounded cost; uncontrolled/unjustified resource or model expenditure violating budget. |
| **D** | Disorganized findings, heavy duplication, miscalibrated severities (e.g., style nits marked `P0`), or missing reproduction steps; partial coverage of material changes without stating omissions; unnecessary rework or speculative refactor requests. |
| **C** | Clear structure covering material changes; findings prioritized with stable IDs, locations, severity, and actionable repairs; reasonable scope discipline; reproducible commands recorded; operational cost proportionate to risk. |
| **B** | Crisp, non-duplicative presentation; accurate severity vs. epistemic separation; proposed repairs assessed for regression risk; minimal sufficient checks chosen (smallest boundary that discharges the claim); budget and runtime recorded. |
| **A** | Exemplary signal-to-noise ratio; every finding is decisive, minimal, actionable, and mapped to a concrete test/proof obligation; zero speculative churn; measured operational cost well within declared budget. |
| **A+** | All **A** requirements, plus demonstrated minimal-cost replayability and zero-waste automated validation of the review record itself, with verified regression-safety of all required repairs. |

---

## 6. Scoring Calculus and Ambiguity Resolutions

### 6.1 Ordinal Scale and Weakest-Link Formula

Grades are strictly ordered:

$$E < D < C < B < A < A+$$

For any subject whose five gates $G_1, G_2, G_3, G_4, G_5$ are **all assessed** (none is `null`):

$$G = \min(G_1, G_2, G_3, G_4, G_5), \qquad \text{ScoreToken} = \text{concat}(\text{Level}, G)$$

Capability level (`L1`–`L5`) and engineering grade (`E`–`A+`) remain strictly independent.

### 6.2 Resolution of `SCORING.md` Ambiguities

Three ambiguities exist in [`SCORING.md`](SCORING.md) Version `2.0.0`. This standard resolves them explicitly and **MUST** enforce the resolved rules:

| # | Ambiguity in `SCORING.md` v2.0.0 | Resolution in `REVIEWING.md` v0.1.0 |
|---|---|---|
| 1 | Section 1.4 states an incomplete assessment cannot emit a completed score token, yet Section 7 Scenario 4 / Vector 4 emits `L3E` while `G4` is `null` (unassessed). | **If any required gate is `null`, `is_complete = false`, `composite_grade = null`, and `score_token = null`.** Established `E`-level failures remain explicitly visible via `established_failure_ceiling = "E"`, `grade_ceiling = "E"`, and the active `P0`/`P1` findings. Missing evidence never hides a known failure, and a known failure never fabricates a completed five-gate token. |
| 2 | Section 3.4 leaves mutation detection ratios in `0.60 <= R < 0.70` unclassified (`D` says `R < 0.60`; `C` says `R >= 0.70`). | **All numeric intervals are complete, disjoint, and half-open** (except the closed top point `R = 1.00`): see Section 11.2. Specifically, `0.60 <= R < 0.70` is classified as **`D`** (marginal-D ceiling, distinct from `0.50 <= R < 0.60` in diagnostic notes, and strictly below `C` which starts at `0.70`). |
| 3 | Section 5 item 5 writes $\text{Score}_{\text{sys}} = \min(\text{Score}_{c1}, \dots, \text{Score}_{cn})$, which conflates capability level (`L`) and engineering grade (`G`) when components have different levels (e.g., `L1A+` vs `L5E`). | **System capability and system engineering quality are computed separately.** `system_grade = min(component_grades)` across fully assessed components (or `null` if any component is incomplete, retaining `system_established_failure_ceiling = "E"` if any component has an `E`). `system_capability` is determined by the delivered architectural capability of the composed system under Section 4 / [`SCORING.md`](SCORING.md) Section 2—never by taking a lexicographic min of `L<k><G>` strings. |

### 6.3 Grade Ceiling and Established Failure Semantics

- `grade_ceiling`: The minimum grade among all **assessed** gates (plus any explicit critical-mutant or rule cap). If no gate is assessed, `grade_ceiling = null`.
- `established_failure_ceiling`: Set to `"E"` whenever at least one assessed gate is `E` or an established `E`-level finding exists; otherwise `null`.
- **Anti-concealment invariant (`RULE_REV_012`):** Setting `composite_grade = null` due to an unassessed gate **MUST NOT** erase `established_failure_ceiling = "E"` or downgrade any `P0`/`P1` finding.
- **Anti-conflation invariant (`RULE_REV_013`):** An unassessed gate (`null`) represents missing evidence, **MUST NOT** be encoded as `E`, and **MUST NOT** be reported as a demonstrated defect.

### 6.4 Consistency Check Examples for the Calculus

1. `[G1: A, G2: A, G3: B, G4: null, G5: A]`, level `L4`:
   - `is_complete = false`, `composite_grade = null`, `score_token = null`, `grade_ceiling = "B"`, `established_failure_ceiling = null`.
2. `[G1: B, G2: B, G3: E, G4: null, G5: B]`, level `L3`:
   - `is_complete = false`, `composite_grade = null`, `score_token = null`, `grade_ceiling = "E"`, `established_failure_ceiling = "E"`.
   - Known `E` defect stays visible; incomplete score token is withheld.
3. `[G1: A, G2: A, G3: A, G4: D, G5: A]`, level `L4` with mutation `R = 0.65`:
   - `0.65` falls cleanly in `[0.60, 0.70)` -> `G4 = D`.
   - `is_complete = true`, `composite_grade = "D"`, `score_token = "L4D"`, `grade_ceiling = "D"`.
4. System composing Component A (`L1A+`) and Component B (`L4B`):
   - Engineering grade: $\min(A+, B) = B$.
   - System capability is assessed independently from the composed system's actual delivered contract (not assumed to be `L1` solely because a helper is `L1`).

---

## 7. Anomalon-Specific Review Invariants

These stable rule IDs apply across Anomalon whenever the corresponding structure is present.

### 7.1 Projection Obstruction (`RULE_REV_020`)

A successful local check does not establish global correctness. Reviewers **MUST** identify the additional hypotheses required to compose individually valid results.

For any representation or projection $q : X \to Q$ and demanded predicate $P : X \to \text{Bool}$ claimed to descend through $q$, the reviewer **MUST** investigate whether:

$$q(x) = q(y) \implies P(x) = P(y).$$

A concrete pair $(x, y)$ with $q(x) = q(y)$ and $P(x) \ne P(y)$ establishes a **projection obstruction**: $q$ has forgotten a distinction required by $P$.

Reviewers **MUST** apply `RULE_REV_020` to:
- Receipt projections.
- Canonical serialization (e.g., JSON/CBOR collisions, loss of key ordering or numeric type).
- Evidence summaries and dashboards.
- Mathematical abstractions and quotient models.
- Database transformations, views, and `COALESCE` projections.
- API and FFI boundaries.
- Aleph IR retrieval keys and embeddings.
- Formal-to-executable correspondence maps.

### 7.2 Symbol Game Descent (`RULE_REV_021`)

For a partial move $m$ and a surjective quotient $q : X \to Q$, reviewers **MUST** distinguish four separate properties:

1. **Preservation of demand observations:** $q(x) = q(y) \implies P(x) = P(y)$.
2. **Preservation of enabledness:** $q(x) = q(y) \implies (x \in \operatorname{dom}(m) \iff y \in \operatorname{dom}(m))$.
3. **Preservation of results (on enabled inputs):** $q(x) = q(y) \land x, y \in \operatorname{dom}(m) \implies q(m(x)) = q(m(y))$.
4. **Preservation under future declared moves:** Stability across a declared move family $\mathcal{M}' \supseteq \{m\}$.

Reviewers **MUST NOT** claim preservation under arbitrary future moves from evidence covering only the current move family.

### 7.3 Obstruction, Repair and Lift (`RULE_REV_022`)

Reviewers **MUST** keep the following eight statuses strictly distinct:

1. `established_obstruction` (concrete witness/counterexample recorded)
2. `proposed_repair` (described, not applied)
3. `executed_repair` (applied, not verified)
4. `verified_repair` (applied and checked against the original obstruction and non-regression controls)
5. `structural_lift` (quotient refined or interface enlarged to retain the missing distinction, not yet verified)
6. `verified_lift` (refined structure checked for descent and original-obstruction elimination)
7. `residual_obstruction` (remaining defect after repair/lift)
8. `exhausted_search_budget` (search terminated by budget/time limit without finding a witness or repair)

**Explicit prohibitions:**
- A decrease in a selected obstruction functional **MUST NOT** be cited as establishing complete correctness.
- A zero residual under one detector **MUST NOT** be cited as establishing adequacy of that detector.
- An exhausted search **MUST NOT** be cited as establishing impossibility.
- A successful repair **MUST NOT** automatically authorize the repaired result without re-review (Section 14.3).

### 7.4 Aleph IR and Computational Reuse (`RULE_REV_023`)

Reviewers **MUST** distinguish six distinct operations:

1. Retrieval of a relevant record.
2. Retrieval of an equivalent statement (semantic equivalence under matching hypotheses and domains).
3. Trusted caching of a previously verified result.
4. Independent certificate verification.
5. Verified proof transport (mapping hypotheses and types across contexts).
6. Verified composition of retrieved results.

Matching identifiers, hashes, names, embeddings, or checker configurations is insufficient to establish mathematical equivalence. Reviews of reuse paths **MUST** require negative controls for:
- Stale evidence (revision mismatch).
- Ambiguous matches (multiple distinct records sharing a projection/name).
- False equivalence (syntactically similar, semantically distinct statements).
- Incompatible hypotheses (stronger conclusion or weaker premise than retrieved).
- Invalid composition (domain, numeric, or authority mismatch at the join).

### 7.5 Woland, Gates and Intergates (`RULE_REV_024`)

Reviewers **MUST** distinguish nine separate concepts:

1. Character identity (role/persona label).
2. Character contribution (text or artifact emitted).
3. Character assertion (claim made in prose by a role).
4. Witnessed execution (receipt of an actual command/kernel run).
5. Gate admission (a single gate passing its declared check).
6. Intergate compatibility (joint compatibility across two or more admitted gates).
7. Mathematical verification (formal check of statement relative to axioms/terms).
8. Terminal disposition (workflow exit state, e.g., `GREEN`/`RED`/`BLOCKED`).
9. Authority (authorization to merge, deploy, or publish).

A character stating that a gate passed is not evidence that the gate passed. A set of locally admitted contributions need not admit a joint composition. A terminal disposition does not establish mathematical completeness.

### 7.6 Trace, Narrative and Novella (`RULE_REV_025`)

Reviewers **MUST** preserve the strict separation of three layers:

1. **Trace:** Machine-readable execution evidence (receipts, logs, hashes, ASTs, kernel outputs).
2. **Narrative:** Human-readable technical explanation citing the trace.
3. **Novella:** Literary or pedagogical presentation of the narrative.

A narrative **MAY** explain evidence but **MUST NOT** manufacture it. A novella **MAY** transform presentation but **MUST NOT** promote the epistemic status or score of a claim. Literary quality is not mathematical verification.

---

## 8. Mandatory Adversarial Review Procedure

Every gate-bearing review (`L3`–`L5`) **MUST** execute the following six phases in order and record their outputs.

### Phase A — Establish the Review Boundary

- Pin the artifact(s), exact repository revision(s) (base SHA and head SHA for PRs), and SHA-256 content hashes.
- Declare the computational profile (`Exact`, `Quantized`, `Numerical`, `Symbolic/Formal`, `Non-Numeric`).
- List the claims under review, applicable rules (`SCORING.md` and `REVIEWING.md`), and trust assumptions.
- Distinguish the **scope of the change** from the **scope of its consequences** (downstream callers, schemas, proofs).
- Record explicit exclusions and unavailable material.

### Phase B — Reconstruct the Contract

- Independently derive preconditions, postconditions, invariants, quantifiers, domain restrictions, failure modes, and authority boundaries from specifications, callers, and code behavior.
- **MUST NOT** assume comments, variable names, PR descriptions, or docstrings accurately describe implementation behavior.
- Record any divergence between advertised claim and actual contract immediately as a candidate `G1`/`G2` finding.

### Phase C — Attack the Implementation

- Construct adversarial inputs and candidate counterexamples targeting each reconstructed invariant.
- Inspect composition boundaries, direct constructors, deserialization paths, numeric conversions, degenerate cases (empty, zero, negative, max/min, duplicate, NaN/Inf where applicable, NULL), lifecycle/cancellation/resource/budget limits, and hidden hypotheses.
- Where a finite domain is sufficiently small to exhaust within budget, **SHOULD** exhaust it instead of sampling it.

### Phase D — Attack the Verification System

- Challenge the tests, expected values, generators, proof statements, certificate checkers, and acceptance criteria.
- Ask: *Could an incorrect, stubbed, overflowed, or hypothesis-violating implementation still pass this verification system?*
- Check negative controls, independence of oracles, test-runner discovery vs. execution, and mutation sensitivity (Section 11).
- Inspect whether malformed, stale, or forged evidence is rejected fail-closed.

### Phase E — Attack the Review

For **every** material finding (`P0`, `P1`, and any finding affecting a gate ceiling), the reviewer/adversary **MUST** answer all seven questions:

1. Is the violated contract actually required (not just preferred)?
2. Does the counterexample satisfy **all** hypotheses of the claim?
3. Is the failing path actually reachable within the declared scope?
4. Is the claimed consequence established by evidence (not extrapolated)?
5. Could the behavior be intentional and documented by the declared contract?
6. Does the proposed repair preserve existing valid behavior?
7. Have we confused missing evidence (`UNASSESSED`) with a demonstrated failure (`E`)?

Withdraw or downgrade any finding that fails these checks, recording the reason so the self-correction remains auditable.

### Phase F — Adjudicate

Produce the final structured adjudication:

- Established findings (surviving Phase E).
- Unresolved findings and withdrawn findings (with reason).
- Evidence limitations and excluded scope.
- Required repairs vs. optional improvements.
- Five-gate scores for each assessed subject (`implementation`, `verification_system`, `review`).
- Grade ceilings and `established_failure_ceiling` (if any).
- Certification completeness (`is_complete`).
- Merge disposition (`GREEN`, `AMBER`, `RED`, `BLOCKED`).
- Remaining obligations and invalidation triggers.

A reviewer **MUST NOT** silently omit an established failure because it is inconvenient or out of the author's preferred narrative.

---

## 9. Reviewer, Adversary and Adjudicator

This standard separates three **functional roles**:

| Role | Primary Responsibility | Prohibited Shortcut |
|---|---|---|
| **Reviewer** | Reconstructs contracts, inspects artifacts, gathers evidence, and proposes candidate findings. | **MUST NOT** silently adjudicate its own unchallenged findings as established. |
| **Adversary** | Attacks the implementation, the verification system, and the Reviewer's candidate findings (Phases C, D, E). | **MUST NOT** invent ungrounded objections without attempting hypothesis validation. |
| **Adjudicator** | Evaluates surviving evidence, sets epistemic statuses, assigns gate scores, grade ceilings, and merge disposition (Phase F). | **MUST NOT** erase an established failure or emit a completed token when a required gate is `null`. |

These are functional roles, **not** a mandate for three separate models or processes. Unnecessary multi-model orchestration adds cost without guaranteeing independence.

### 9.1 Independence Classifications

Every `ReviewScoringRecordV0` **MUST** declare its `independence_level`:

| `independence_level` | Definition | Maximum Eligible Review Engineering Grade (`G4`/`G5` Cap) |
|---|---|---|
| `SELF_REVIEW` | Same author/agent performs Reviewer, Adversary, and Adjudicator on own change. | Capped at **`C`** for gate-bearing operational reviews (disclosure required). |
| `SINGLE_AGENT_ROLE_SEPARATED` | Non-author single reviewer/agent executes explicit separate Reviewer, Adversary, and Adjudicator passes. | Eligible up to **`B`** (self-critique is **MUST NOT** be represented as independent external verification). |
| `INDEPENDENT_DUAL` | Distinct reviewer/agent and distinct adversary or independent checker/replay environment. | Eligible up to **`A`**. |
| `INDEPENDENT_EXTERNAL_REPLAY` | Independent human/external review plus independent alternate harness/kernel replay from pinned artifacts. | Eligible up to **`A+`**. |

A single reviewer executing all three roles explicitly satisfies the role-separation procedure (`SINGLE_AGENT_ROLE_SEPARATED`), but **MUST NOT** claim external independence.

---

## 10. Finding Classification

### 10.1 Severity Levels (Independent of Epistemic Status)

| Severity | Meaning |
|---|---|
| `P0` | Critical invariant violation, false verification, unsafe authority escalation, material data/evidence corruption, or decisive correctness failure. |
| `P1` | Material semantic, composition, verification, or lifecycle defect. |
| `P2` | Bounded defect, maintainability issue, or noncritical evidence deficiency. |
| `P3` | Optional improvement or editorial issue. |

Severity measures **impact if true**. Epistemic status measures **strength of evidence**. They **MUST** remain independent (e.g., a suspected critical issue with no reproduced witness is `P0` + `CONJECTURE`, not `P0` + `CHECKED`).

### 10.2 Epistemic Classifications

| Status | Precise Definition |
|---|---|
| `PROVED` | Derived by a complete, kernel-checked formal proof over explicitly listed axioms/terms, with statement correspondence audited. |
| `CHECKED` | Verified by an executed, reproducible test, oracle, sanitizer, mutation run, or finite exhaustive computation with recorded receipt. |
| `SOURCE_ESTABLISHED` | Directly established by inspection of the pinned source text at exact revision and line span, without needing dynamic execution for the claim (e.g., presence of `sorry` or missing `NOT NULL`). |
| `AUTHOR_REPORTED` | Stated by the artifact author or prior PR/log without independent reproduction in this review. |
| `ASSUMED` | Taken as an explicit premise/term of the analysis; not derived or checked here. |
| `CONJECTURE` | Plausible hypothesis or suspected issue lacking decisive source or execution evidence. |
| `UNASSESSED` | Required check or inspection was not performed, could not run, or source material was unavailable. |
| `REFUTED` | Disproved by a valid counterexample or withdrawn after Phase E self-attack (e.g., violated claim hypothesis). |

**Status ceiling rule (`RULE_REV_014`):** A finding **MUST NOT** receive a stronger epistemic classification than its attached evidence supports.

### 10.3 Required Fields for Every Material Finding

Every `P0`, `P1`, and gate-capping `P2` finding **MUST** include all 13 fields:

1. `finding_id` (stable identifier, e.g., `REV-2027-001`)
2. `violated_rule` (rule ID from `SCORING.md` or `REVIEWING.md`)
3. `source_location` (file path, revision/SHA, symbol, line span)
4. `relevant_claim` (exact claim or contract under review)
5. `preconditions` (hypotheses under which the defect occurs)
6. `counterexample_or_evidence` (concrete witness, command output, or receipt ref)
7. `actual_behavior` (what the artifact actually does)
8. `required_behavior` (what the contract requires)
9. `consequence` (impact on correctness, safety, authority, or composition)
10. `severity` (`P0`–`P3`)
11. `epistemic_status` (one of the 8 statuses in Section 10.2)
12. `required_repair` (minimal corrective change, or explicit escalation if obstructed)
13. `regression_obligation` (test, negative control, or proof obligation preventing recurrence)

---

## 11. Mutation Testing Standard

### 11.1 Conservative Accounting Formula and Ledger

Every mutation campaign **MUST** track all seven counts separately:

- `generated`: Total mutant specifications created.
- `killed`: Executed; test suite failed as expected with attribution to the mutant.
- `survived`: Executed; all tests passed despite the injected fault.
- `demonstrably_equivalent`: Proven or rigorously justified semantically equivalent within assessed scope (excluded from denominator only with written justification).
- `invalid`: Syntax error, compile error, or structurally inadmissible mutant (excluded from denominator only with written justification; **MUST NOT** count as a kill).
- `inconclusive`: Timed out, crashed harness, or non-deterministic failure without test attribution (**MUST NOT** count as a kill).
- `unrun`: Generated and eligible, but not executed.

Balance invariant (`RULE_REV_015`):

$$\text{generated} = \text{killed} + \text{survived} + \text{demonstrably\_equivalent} + \text{invalid} + \text{inconclusive} + \text{unrun}.$$

Conservative detection ratio over non-equivalent, valid mutants:

$$R = \frac{K}{K + S + I + U}$$

where $K = \text{killed}$, $S = \text{survived}$, $I = \text{inconclusive}$, $U = \text{unrun}$.

- If $K + S + I + U = 0$, $R = \text{null}$ (never `1.0` or `100%`).
- A timeout (`inconclusive`) **MUST NOT** be counted as a kill.
- A compiler failure caused by an invalid mutant **MUST NOT** be counted as a kill.
- Reviewers **MUST** distinguish mutants **specified** (family listed in plan), **generated** (concrete patch emitted), and **executed** (actually built and run).

### 11.2 Complete, Non-Overlapping Grading Intervals for $R$

| Interval for $R$ | G4 Ceiling | Notes |
|---|---|---|
| `R = null` (empty eligible set) | No mutation bonus; grade by other G4 evidence | Disclose `empty_campaign = true`; cannot claim mutation coverage. |
| $0.00 \le R < 0.50$ | **`E`** | Severe blind spot in fault detection. |
| $0.50 \le R < 0.60$ | **`D`** | Insufficient fault detection. |
| $0.60 \le R < 0.70$ | **`D`** | Marginal-D (explicitly resolves the `SCORING.md` v2.0.0 gap; still below `C`). |
| $0.70 \le R < 0.85$ | **`C`** | Baseline acceptable detection on non-critical paths. |
| $0.85 \le R < 0.95$ | **`B`** | Strong detection across core and boundary paths. |
| $0.95 \le R < 1.00$ | **`A`** | Near-complete detection; remaining outcomes fully disclosed. |
| $R = 1.00$ | **`A+`** eligible (requires independent replay and blind-spot challenge for `A+`; otherwise **`A`**) | Zero survived, inconclusive, or unrun eligible mutants. |

### 11.3 Critical Mutant Rule (`RULE_REV_016`)

Designated **critical mutants** are mutants that disable a sovereign invariant (e.g., removing an authorization check, allowing `sorry`/`Admitted`, bypassing exact arithmetic, or accepting a stale certificate).

- A high aggregate $R$ (even `R = 0.99`) **MUST NOT** conceal a surviving or inconclusive critical mutant.
- If **any** designated critical mutant is `survived`, `inconclusive`, or `unrun`, G4 is capped at **`E`** (if `survived`) or **`null`/unassessed** (if `unrun`/`inconclusive` and no other decisive check kills it).

### 11.4 Mandatory Mutation Families

Applicable mutation campaigns **SHOULD** select from and report coverage against these 16 families (explicitly marking any family not applicable to the artifact):

1. Removed validation.
2. Reversed comparison (`<` $\leftrightarrow$ `<=`, `==` $\leftrightarrow$ `!=`).
3. Boundary off-by-one (`n` $\leftrightarrow$ `n ± 1`).
4. Dropped hypothesis / weakened precondition.
5. Weakened equality (e.g., approximate/subset check replacing exact equality).
6. Incorrect quantifier (`∀` $\leftrightarrow$ `∃` or swapped order).
7. Ignored error (`Result` dropped, catch-and-continue, silent default).
8. Fabricated success (hardcoded `PASS` / `Ok(())` / `true`).
9. Incorrect authority promotion (raising `AuthorityEffect` or skipping gate).
10. Missing evidence binding (dropping hash, revision, or receipt ID check).
11. Incorrect canonicalization (dropping sort, precision, or type tag).
12. Budget bypass (skipping step/cost/timeout decrement or limit check).
13. Stale certificate acceptance (ignoring revision/digest mismatch).
14. Invalid quotient descent (collapsing distinct demand-relevant states).
15. Incorrect composition (swapping operand/stage order or dropping compatibility check).
16. Disabled negative control (removing or weakening an assertion expected to reject).

---

## 12. Language-Specific Review Profiles

Each profile builds on the rule IDs in [`SCORING.md`](SCORING.md) Section 4 without duplicating their prose.

### 12.1 SQL (`RULE_SQL_001`–`RULE_SQL_007`)

1. **Failure modes:** 3-valued NULL logic bypassing `CHECK` constraints, `COALESCE` conflating NULL/0/`""`, window frame shifts from `ORDER BY` inside `OVER ()`, non-reversible migrations, precision/scale truncation, missing transaction locks, accidental Cartesian joins, SQL injection via dynamic identifiers.
2. **Source inspection:** Dialect declaration, `NOT NULL` pairing on constraints, window frame bounds, parameterization/allowlists, transaction isolation and lock order, `down.sql` data preservation.
3. **Execution evidence:** Live database tests against the declared engine version, forward + reverse migration round-trip with populated rows, representative `EXPLAIN ANALYZE` plans.
4. **Negative controls:** Inserting `NULL`, boundary precision overflow, duplicate/concurrent conflicting writers, malformed identifier strings, rollback after post-migration writes.
5. **Independent oracles:** Exact relational set calculation in a separate script (e.g., Python `Decimal`), schema diff tool comparing pre-up vs. post-down state.
6. **Mutation families:** Removed validation (`NOT NULL` drop), reversed comparison, boundary off-by-one, dropped `WHERE`/join predicate, altered window frame, incorrect precision/rounding.
7. **Trust-boundary limitations:** Engine version differences (SQLite vs. PostgreSQL vs. DuckDB); planner stats depend on data distribution; static SQL lint cannot verify live lock contention.
8. **Formal/executable correspondence:** Confirm schema invariants match domain entity invariants and any exported SQL-to-code mapping (e.g., `NUMERIC(18,4)` to `Decimal`).

### 12.2 Lean 4 (`RULE_LEAN_001`–`RULE_LEAN_006`)

1. **Failure modes:** Theorem proving a weaker/vacuous claim ($P \to P$ or from contradictory hypotheses), transitive `sorryAx` or custom axiom, `partial def` masquerading as total proof, unexamined `#eval`/native-compiler trust, definitional drift between formal statement and advertised scientific claim.
2. **Source inspection:** Exact exported theorem signature, implicit hypotheses, section variables, `axiom` declarations, `partial` / `unsafe` / `implemented_by` usage, Lean toolchain pin.
3. **Execution evidence:** Pinned `lake build <target>` exit status, `#print axioms <theorem>` output, independent statement diff against the advertised claim.
4. **Negative controls:** Attempting to compile a mutant removing a hypothesis or introducing `sorry` (must be caught by axiom audit), external checker replay where available.
5. **Independent oracles:** Alternate Lean kernel checker (e.g., `lean4checker` / comparator), human line-by-line semantic comparison between English claim and formal type.
6. **Mutation families:** Dropped hypothesis, incorrect quantifier, weakened equality, `sorry` injection, invalid quotient descent, wrong domain restriction.
7. **Trust-boundary limitations:** Kernel acceptance establishes *derivability of the typed statement from the reported axioms*, **NOT** that the typed statement matches the informal scientific claim or that native evaluation matches the kernel.
8. **Formal/executable correspondence:** Separate noncomputable theorems from executable code; require explicit refinement/equivalence proofs or differential test receipts connecting executable behavior to formal definitions.

### 12.3 C# / .NET (`RULE_CS_001`–`RULE_CS_006`)

1. **Failure modes:** Unchecked arithmetic inside callees of a `checked {}` block, runtime nulls slipping past `#nullable enable` / `!` operator, undisposed unmanaged handles, dropped `CancellationToken`, non-atomic shared state, unsafe `Span<T>`/pointer errors, silent decimal/float conversion.
2. **Source inspection:** Project `<CheckForOverflowUnderflow>`, callee arithmetic context, deserialization/reflection/P/Invoke validation, `IDisposable`/`IAsyncDisposable`, `CancellationToken` propagation, `unsafe` blocks.
3. **Execution evidence:** `dotnet test` with pinned SDK, Release-mode arithmetic tests, null-injection deserialization tests, concurrency stress checks where applicable.
4. **Negative controls:** Overflowing callee input, JSON containing `null` for non-nullable property, pre-cancelled `CancellationToken`, malformed P/Invoke buffer.
5. **Independent oracles:** Independent exact arithmetic reference (e.g., `BigInteger`/rational script), contract specification tests independent of internal DTOs.
6. **Mutation families:** Removed validation, dropped `checked`, ignored error/exception, dropped `CancellationToken`, reversed comparison, off-by-one.
7. **Trust-boundary limitations:** Nullable analysis is compile-time only; reflection and JSON deserializers bypass constructor invariants unless explicitly validated.
8. **Formal/executable correspondence:** Verify DTO/domain serialization preserves decimal scale, sign, and nullability across service and FFI boundaries.

### 12.4 C++ (`RULE_CPP_001`–`RULE_CPP_005`)

1. **Failure modes:** Signed integer overflow UB, invalid shift width, dangling pointers/views, exception escaping `noexcept`, missing memory ordering on atomics, ABI/layout mismatch across `extern "C"`, uninitialized memory.
2. **Source inspection:** Integer widths/signedness, RAII ownership vs. raw pointers/`std::span`/`std::string_view` lifetimes, `noexcept` destructors/moves, `std::atomic` orderings, `extern "C"` layouts.
3. **Execution evidence:** Build + test under ASan, UBSan (explicit flags recorded, including checks omitted by default such as unsigned overflow where relevant), and TSan for concurrent code.
4. **Negative controls:** Boundary overflow inputs, out-of-bounds index inputs, lifetime-shortened view test, concurrent race test, invalid ABI input.
5. **Independent oracles:** Reference exact/arbitrary-precision implementation in Python/Rust, differential test comparing optimized Release vs. sanitizer Debug builds.
6. **Mutation families:** Boundary off-by-one, reversed comparison, removed bounds check, weakened equality, ignored error code, dropped synchronization.
7. **Trust-boundary limitations:** Clean sanitizer runs cover **only executed paths under the enabled flags**; they do not establish absence of UB on unexecuted inputs or disabled checks.
8. **Formal/executable correspondence:** Verify mathematical specifications map to defined C++ operations without relying on platform-specific widths or optimization-dependent UB.

### 12.5 Python (`RULE_PY_001`–`RULE_PY_006`)

1. **Failure modes:** `bool` accepted where `int` is required (`isinstance(True, int)`), `assert` stripped under `python -O`, `Fraction(float)` encoding IEEE-754 drift, mutable nested fields inside frozen dataclasses, missing runtime validation at public boundary, silent `except Exception:` swallowing errors, untyped dynamic dispatch.
2. **Source inspection:** Public input schemas (Pydantic v2 / runtime validators), `type(x) is not bool` guards, production `assert` usage, `Fraction`/`Decimal` initialization paths, nested container mutability, `mypy --strict` config.
3. **Execution evidence:** `pytest` run under **both normal Python and `python -O`** wherever production assertions could affect correctness, `mypy --strict` with pinned version, coverage of error paths.
4. **Negative controls:** Supply `True`/`False` to integer validators, `0.1` float to exact rational validators, malformed JSON payloads, mutate nested lists/dicts inside supposedly immutable objects, verify rejection under `python -O`.
5. **Independent oracles:** Independent exact rational/symbolic computation, differential check against Rust/Lean implementation where present.
6. **Mutation families:** Removed validation, dropped `bool` guard, `assert` replacing `if ... raise`, ignored error, fabricated success, boundary off-by-one.
7. **Trust-boundary limitations:** `mypy` is static only and does not validate runtime JSON, pickle, or FFI inputs; `pytest` passing without `-O` does not catch stripped production assertions.
8. **Formal/executable correspondence:** Verify Python wrappers preserve exactness, error types, and failure semantics of underlying Rust/C++/formal engines without coercing values to `float`.

### 12.6 Rust (`RULE_RS_001`–`RULE_RS_005`)

1. **Failure modes:** Release-mode wrapping overflow (when `overflow-checks = false`), `saturating_div` panic on zero, direct `slice[i]` panic, invariant bypass via `pub` struct fields or `serde::Deserialize`, unsound `unsafe` block, panic crossing `extern "C"` FFI boundary, swallowed `Result` (`let _ = ...`).
2. **Source inspection:** `Cargo.toml` arithmetic profile settings, `checked_*`/`overflowing_*`/`saturating_*` usage, indexing sites, all constructors (including `From`, `TryFrom`, `Default`, `serde::Deserialize`), `// SAFETY:` comments, `catch_unwind` on FFI exports.
3. **Execution evidence:** `cargo test --release` (or explicit profile matching deployment), `clippy`, `serde` deserialization tests, property tests (`proptest`), `cargo-mutants` campaign where eligible.
4. **Negative controls:** Deserializing invalid JSON/TOML directly into domain types, arithmetic at `MIN`/`MAX`/zero divisors, out-of-bounds indices, invalid FFI inputs, malformed certificates.
5. **Independent oracles:** Separate arbitrary-precision/exact implementation (Python `Fraction`/Lean), differential tests comparing debug vs. release profiles.
6. **Mutation families:** Removed validation, reversed comparison, off-by-one, ignored error (`let _ =`), fabricated `Ok(...)`, missing evidence binding, budget bypass, stale certificate acceptance.
7. **Trust-boundary limitations:** Type-system safety stops at `unsafe` blocks, FFI boundaries, and `pub` construction paths; `cargo test` in debug mode does not reveal release wrapping behavior.
8. **Formal/executable correspondence:** Explicit mapping between Rust types/functions and Lean/Coq specifications; verify numeric ranges (`u64`/`i128` vs. unbounded `Int`/`Nat`) and error translation.

### 12.7 Coq / Rocq (`RULE_COQ_001`–`RULE_COQ_004`)

1. **Failure modes:** Residual section hypotheses, vacuous premises, `Admitted` or custom axioms, unverified extraction mappings to OCaml/Haskell, mismatch between exported theorem statement and informal claim.
2. **Source inspection:** Final theorem types after closing sections, `Print Assumptions <theorem>.` outputs, `Admitted`/`Axiom`/`Parameter` occurrences, custom `Extract` directives.
3. **Execution evidence:** Clean build with pinned Coq/Rocq version, `Print Assumptions` log for every top-level theorem, extracted code test receipts if extraction is claimed.
4. **Negative controls:** Test that axiom-audit script rejects `Admitted` and unadmitted axioms; check counterexample against any loosened informal statement.
5. **Independent oracles:** Alternate checker/exporter where available, manual audit of statement-to-claim correspondence.
6. **Mutation families:** Dropped hypothesis, incorrect quantifier, `Admitted` injection, altered extraction binding, weakened equality.
7. **Trust-boundary limitations:** Kernel acceptance establishes *derivability of the formal theorem from the reported assumptions*, **NOT** informal claim alignment or correctness of custom `Extract` overrides and foreign arithmetic bindings.
8. **Formal/executable correspondence:** Audit every extracted type and primitive operation mapping for operational equivalence and overflow/representation fidelity.

### 12.8 Wolfram|Alpha (Service Profile) (`RULE_WA_001`–`RULE_WA_002`)

1. **Failure modes:** Misinterpreted query string, silent input assumptions (e.g., assuming real vs. complex, positive variable), treating a single returned witness as completeness/uniqueness/global optimality, non-reproducible service drift.
2. **Source inspection:** Exact query string, API version/endpoint, full returned pod set, interpretation/assumptions metadata, date of capture.
3. **Execution evidence:** Stored raw response payload with hash (trace), independent re-check of any returned algebraic identity.
4. **Negative controls:** Query with ambiguous domain (e.g., complex vs. real roots), verify system rejects claiming uniqueness from a partial pod (`success="true"` alone is insufficient).
5. **Independent oracles:** Independent symbolic or exact numerical verification (e.g., SymPy, exact rational arithmetic, Lean/Coq).
6. **Mutation families:** Dropped assumption, witness-as-completeness promotion, altered domain restriction, stale cached response.
7. **Trust-boundary limitations:** Closed remote service; outputs are **untrusted external hints**, never standalone proof or formal certification.
8. **Formal/executable correspondence:** Any result carried into code or formal proof **MUST** be independently re-derived or checked by an admitted local oracle/kernel.

### 12.9 Wolfram Language (Code Profile) (`RULE_WL_001`–`RULE_WL_003`)

1. **Failure modes:** Dirty kernel global state (`x = ...` leaking across cells), `SetPrecision`/`Rationalize` masquerading as exact algebraic recovery, unverified assumptions in `Simplify`/`Refine`/`Integrate`, floating-point fallback inside symbolic simplification.
2. **Source inspection:** Explicit scoping (`Module`/`Block`), `Assumptions` passed to symbolic functions, precision-tracking functions, absence of hidden `N[...]`/`Rationalize[...]` coercion in exact paths.
3. **Execution evidence:** Fresh kernel replay receipt with Wolfram version, exact input script hash, and captured outputs/messages.
4. **Negative controls:** Run with conflicting prior global definitions (verify isolation), test singular/branch-cut points where `Simplify` assumptions fail, pass approximate float to `Rationalize`.
5. **Independent oracles:** Independent exact check (Python `Fraction`/`SymPy`, Rust, or Lean/Coq).
6. **Mutation families:** Dropped assumption, precision downgrade, `Rationalize` injection, global-state leakage, boundary off-by-one.
7. **Trust-boundary limitations:** Closed-source symbolic evaluator; passing symbolic simplification does not constitute a foundational formal proof.
8. **Formal/executable correspondence:** Exported coefficients, identities, or certificates **MUST** be independently verified at the target verifier boundary.

---

## 13. Cross-Component and Cross-Language Review

If components $A$ and $B$ independently satisfy their local contracts, reviewers **MUST NOT** infer:

$$\operatorname{Valid}(A) \land \operatorname{Valid}(B) \implies \operatorname{Valid}(B \circ A)$$

without verifying the required compatibility conditions (`RULE_REV_030`).

### 13.1 Required Composition Checklist

1. **Representation conservation:** Distinct semantic values in $A$'s output map to distinct values in $B$'s input (check `RULE_REV_020`).
2. **Numeric conservation:** Precision, scale, sign, rounding mode, and overflow bounds are conserved (e.g., `i32` vs. `u32`, `NUMERIC(18,4)` vs. `f64`).
3. **Domain compatibility:** $\operatorname{im}(A) \subseteq \operatorname{dom}(B)$ under all reachable inputs (including edge/error states).
4. **Error translation:** Failures in $A$ map to typed failures in $B$, never silent defaults, panics across FFI, or fabricated success.
5. **Authority conservation:** $B$ cannot treat $A$'s advisory/heuristic output as certified authority.
6. **Resource conservation:** Total step, time, memory, and paid-model budgets are conserved across the composition.
7. **Evidence conservation:** Provenance, revision SHAs, digests, and computational profiles survive handoffs intact.
8. **Dependency validity:** Shared assumptions/terms are compatible and non-circular.
9. **Serialization fidelity:** Round-trip serialization/deserialization preserves invariants across formats and canonicalization schemes.
10. **Formal model correspondence:** Executable $B \circ A$ faithfully implements the composed formal specification.

### 13.2 Finite Counterexamples to Automatic Globalization

1. **Signedness wrap (numeric conservation):** $A$ (C#) returns valid `int = -1`. $B$ (Rust FFI) expects valid `u32`. Both are locally valid; $B \circ A$ silently turns `-1` into `4294967295`.
2. **Boolean coercion (representation conservation):** $A$ (JSON/Python) emits `{"count": true}`, locally valid JSON. $B$ (Python `isinstance(x, int)`) admits `True` as `1`. Both pass narrow local tests; composition accepts a boolean as a count.
3. **Float-to-Fraction drift (numeric + serialization fidelity):** $A$ outputs `0.1` as IEEE-754 float (valid `Numerical`). $B$ parses it with `Fraction(0.1)` (valid `Exact` constructor on float input). Composition yields `3602879701896397/36028797018963968` instead of `1/10`.
4. **Canonical key drop (evidence conservation):** $A$ verifies receipt `{id: "r1", rev: "aaa", status: "PASS"}`. Projection $q$ drops `rev` to `{id: "r1", status: "PASS"}`. $B$ accepts the receipt for revision `"bbb"`. Both $A$ and $B$ look locally clean; $B \circ q \circ A$ accepts stale evidence.

---

## 14. Merge Disposition and Certification

### 14.1 Independent Merge Dispositions

A merge disposition is **not** a composite engineering score:

| Disposition | Meaning |
|---|---|
| `GREEN` | Required acceptance conditions for the **explicitly declared scope** are established, with no unresolved blocking `P0`/`P1` defects in scope. |
| `AMBER` | Localized corrective work is required before acceptance, without a fundamental architectural obstruction. |
| `RED` | Material correctness, false verification, unsafe authority, or architectural obstruction blocks merge. |
| `BLOCKED` | Required evidence, source material, or tool execution is unavailable (not a demonstrated defect, and not an approval). |

### 14.2 Scope-Limited and Conditional Acceptance

- A **migration PR** (e.g., relocating files or renaming modules) **MAY** receive `GREEN` within its explicitly restricted migration scope while operational certification remains `UNASSESSED` (`composite_grade = null`).
- Every acceptance **MUST** state its exact scope and exclusions.
- **Anti-permanence rule (`RULE_REV_031`):** Migration exceptions **MUST NOT** become permanent correctness exemptions. Outstanding obligations **MUST** be recorded in `outstanding_obligations` with owners/targets.
- **Conditional acceptance:** Permitted only for bounded `AMBER` items with explicit follow-up verification obligations and non-blocking severity.
- **Refusal to certify:** The correct outcome whenever required evidence is missing, a critical gate is `E`, or scope exceeds available verification. A review that correctly refuses certification is successful review work (see Scenario 24).

### 14.3 Re-Review and Evidence Invalidation

Any material change to a reviewed artifact—including code edits, dependency bumps, toolchain changes, profile changes, or modified test/proof inputs—**invalidates** prior receipts bound to the old hash/revision unless the unaffected portion is explicitly scoped and justified. Affected gates **MUST** be re-evaluated before claiming current compliance.

---

## 15. Machine-Readable Review Record (`ReviewScoringRecordV0`)

### 15.1 Draft 2020-12 JSON Schema

```json
{
  "$schema": "https://json-schema.org/draft/2020-12/schema",
  "$id": "https://anomalon.org/schemas/review-scoring-record.v0.json",
  "title": "ReviewScoringRecordV0",
  "type": "object",
  "additionalProperties": false,
  "required": [
    "schema_version",
    "rubric_version",
    "review_id",
    "reviewed_artifact",
    "base_revision",
    "head_revision",
    "artifact_content_hashes",
    "review_scope",
    "excluded_scope",
    "computational_profiles",
    "reviewer_identity",
    "review_capability_level",
    "implementation_assessment",
    "verification_system_assessment",
    "review_assessment",
    "findings",
    "evidence_references",
    "tool_execution_receipts",
    "test_accounting",
    "mutation_accounting",
    "independence_level",
    "certification_complete",
    "merge_disposition",
    "outstanding_obligations",
    "authority_effect",
    "evaluation_timestamp"
  ],
  "$defs": {
    "grade": {
      "type": ["string", "null"],
      "enum": ["E", "D", "C", "B", "A", "A+", null]
    },
    "nonNullGrade": {
      "type": "string",
      "enum": ["E", "D", "C", "B", "A", "A+"]
    },
    "level": {
      "type": ["string", "null"],
      "enum": ["L1", "L2", "L3", "L4", "L5", null]
    },
    "profile": {
      "type": "string",
      "enum": ["Exact", "Quantized", "Numerical", "Symbolic/Formal", "Non-Numeric"]
    },
    "epistemicStatus": {
      "type": "string",
      "enum": [
        "PROVED",
        "CHECKED",
        "SOURCE_ESTABLISHED",
        "AUTHOR_REPORTED",
        "ASSUMED",
        "CONJECTURE",
        "UNASSESSED",
        "REFUTED"
      ]
    },
    "subjectAssessment": {
      "type": "object",
      "additionalProperties": false,
      "required": [
        "standard",
        "capability_level",
        "gates",
        "is_complete",
        "grade_ceiling",
        "established_failure_ceiling",
        "composite_grade",
        "score_token"
      ],
      "properties": {
        "standard": {
          "type": "string",
          "enum": ["SCORING.md@2.0.0", "REVIEWING.md@0.1.0"]
        },
        "capability_level": { "$ref": "#/$defs/level" },
        "gates": {
          "type": "object",
          "additionalProperties": false,
          "required": ["G1", "G2", "G3", "G4", "G5"],
          "properties": {
            "G1": { "$ref": "#/$defs/grade" },
            "G2": { "$ref": "#/$defs/grade" },
            "G3": { "$ref": "#/$defs/grade" },
            "G4": { "$ref": "#/$defs/grade" },
            "G5": { "$ref": "#/$defs/grade" }
          }
        },
        "is_complete": { "type": "boolean" },
        "grade_ceiling": { "$ref": "#/$defs/grade" },
        "established_failure_ceiling": {
          "type": ["string", "null"],
          "enum": ["E", null]
        },
        "composite_grade": { "$ref": "#/$defs/grade" },
        "score_token": {
          "type": ["string", "null"],
          "pattern": "^L[1-5](E|D|C|B|A\\+?)$"
        }
      }
    },
    "finding": {
      "type": "object",
      "additionalProperties": false,
      "required": [
        "finding_id",
        "violated_rule",
        "source_location",
        "relevant_claim",
        "preconditions",
        "counterexample_or_evidence",
        "actual_behavior",
        "required_behavior",
        "consequence",
        "severity",
        "epistemic_status",
        "required_repair",
        "regression_obligation"
      ],
      "properties": {
        "finding_id": { "type": "string", "minLength": 1 },
        "violated_rule": { "type": "string", "minLength": 1 },
        "source_location": { "type": "string", "minLength": 1 },
        "relevant_claim": { "type": "string", "minLength": 1 },
        "preconditions": { "type": "string", "minLength": 1 },
        "counterexample_or_evidence": { "type": "string", "minLength": 1 },
        "actual_behavior": { "type": "string", "minLength": 1 },
        "required_behavior": { "type": "string", "minLength": 1 },
        "consequence": { "type": "string", "minLength": 1 },
        "severity": { "type": "string", "enum": ["P0", "P1", "P2", "P3"] },
        "epistemic_status": { "$ref": "#/$defs/epistemicStatus" },
        "required_repair": { "type": "string", "minLength": 1 },
        "regression_obligation": { "type": "string", "minLength": 1 }
      }
    },
    "evidenceRef": {
      "type": "object",
      "additionalProperties": false,
      "required": ["ref_id", "path_or_uri", "sha256", "revision", "epistemic_status"],
      "properties": {
        "ref_id": { "type": "string", "minLength": 1 },
        "path_or_uri": { "type": "string", "minLength": 1 },
        "sha256": { "type": ["string", "null"], "pattern": "^[a-f0-9]{64}$" },
        "revision": { "type": ["string", "null"] },
        "epistemic_status": { "$ref": "#/$defs/epistemicStatus" }
      }
    },
    "toolReceipt": {
      "type": "object",
      "additionalProperties": false,
      "required": [
        "receipt_id",
        "command",
        "tool_version",
        "working_directory",
        "revision",
        "exit_status",
        "independently_reproduced"
      ],
      "properties": {
        "receipt_id": { "type": "string", "minLength": 1 },
        "command": { "type": "string", "minLength": 1 },
        "tool_version": { "type": "string", "minLength": 1 },
        "working_directory": { "type": "string", "minLength": 1 },
        "revision": { "type": "string", "minLength": 1 },
        "exit_status": { "type": "integer" },
        "independently_reproduced": { "type": "boolean" },
        "output_sha256": { "type": ["string", "null"], "pattern": "^[a-f0-9]{64}$" }
      }
    }
  },
  "properties": {
    "schema_version": { "type": "string", "const": "0.1.0" },
    "rubric_version": { "type": "string", "const": "REVIEWING.md@0.1.0" },
    "review_id": { "type": "string", "minLength": 1 },
    "reviewed_artifact": {
      "type": "object",
      "additionalProperties": false,
      "required": ["path", "language_profile", "artifact_kind"],
      "properties": {
        "path": { "type": "string", "minLength": 1 },
        "language_profile": {
          "type": "string",
          "enum": [
            "SQL",
            "Lean 4",
            "C#",
            "C++",
            "Python",
            "Rust",
            "Coq/Rocq",
            "WolframAlpha",
            "WolframLanguage",
            "Mixed",
            "Other"
          ]
        },
        "artifact_kind": { "type": "string", "minLength": 1 }
      }
    },
    "base_revision": { "type": ["string", "null"] },
    "head_revision": { "type": "string", "minLength": 1 },
    "artifact_content_hashes": {
      "type": "object",
      "minProperties": 1,
      "additionalProperties": { "type": "string", "pattern": "^[a-f0-9]{64}$" }
    },
    "review_scope": { "type": "string", "minLength": 1 },
    "excluded_scope": { "type": "array", "items": { "type": "string" } },
    "computational_profiles": {
      "type": "array",
      "minItems": 1,
      "items": { "$ref": "#/$defs/profile" }
    },
    "reviewer_identity": { "type": "string", "minLength": 1 },
    "review_capability_level": { "$ref": "#/$defs/level" },
    "implementation_assessment": { "$ref": "#/$defs/subjectAssessment" },
    "verification_system_assessment": { "$ref": "#/$defs/subjectAssessment" },
    "review_assessment": { "$ref": "#/$defs/subjectAssessment" },
    "findings": { "type": "array", "items": { "$ref": "#/$defs/finding" } },
    "evidence_references": { "type": "array", "items": { "$ref": "#/$defs/evidenceRef" } },
    "tool_execution_receipts": { "type": "array", "items": { "$ref": "#/$defs/toolReceipt" } },
    "test_accounting": {
      "type": "object",
      "additionalProperties": false,
      "required": [
        "proposed",
        "implemented",
        "discovered",
        "executed",
        "passed",
        "failed",
        "skipped",
        "inconclusive",
        "independently_reproduced"
      ],
      "properties": {
        "proposed": { "type": "integer", "minimum": 0 },
        "implemented": { "type": "integer", "minimum": 0 },
        "discovered": { "type": "integer", "minimum": 0 },
        "executed": { "type": "integer", "minimum": 0 },
        "passed": { "type": "integer", "minimum": 0 },
        "failed": { "type": "integer", "minimum": 0 },
        "skipped": { "type": "integer", "minimum": 0 },
        "inconclusive": { "type": "integer", "minimum": 0 },
        "independently_reproduced": { "type": "integer", "minimum": 0 }
      }
    },
    "mutation_accounting": {
      "type": "object",
      "additionalProperties": false,
      "required": [
        "generated",
        "killed",
        "survived",
        "demonstrably_equivalent",
        "invalid",
        "inconclusive",
        "unrun",
        "conservative_ratio",
        "critical_mutants_survived",
        "critical_mutants_unresolved"
      ],
      "properties": {
        "generated": { "type": "integer", "minimum": 0 },
        "killed": { "type": "integer", "minimum": 0 },
        "survived": { "type": "integer", "minimum": 0 },
        "demonstrably_equivalent": { "type": "integer", "minimum": 0 },
        "invalid": { "type": "integer", "minimum": 0 },
        "inconclusive": { "type": "integer", "minimum": 0 },
        "unrun": { "type": "integer", "minimum": 0 },
        "conservative_ratio": { "type": ["number", "null"], "minimum": 0.0, "maximum": 1.0 },
        "critical_mutants_survived": { "type": "integer", "minimum": 0 },
        "critical_mutants_unresolved": { "type": "integer", "minimum": 0 }
      }
    },
    "independence_level": {
      "type": "string",
      "enum": [
        "SELF_REVIEW",
        "SINGLE_AGENT_ROLE_SEPARATED",
        "INDEPENDENT_DUAL",
        "INDEPENDENT_EXTERNAL_REPLAY"
      ]
    },
    "certification_complete": { "type": "boolean" },
    "merge_disposition": {
      "type": "string",
      "enum": ["GREEN", "AMBER", "RED", "BLOCKED"]
    },
    "outstanding_obligations": { "type": "array", "items": { "type": "string" } },
    "authority_effect": { "type": "string", "const": "None" },
    "evaluation_timestamp": { "type": "string", "format": "date-time" }
  }
}
```

### 15.2 Semantic Validation Requirements Beyond JSON Schema

A validator **MUST** reject any `ReviewScoringRecordV0` failing any of the following rules:

1. **Completeness vs. token lock:** For each of the three `subjectAssessment` blocks, if any gate in `G1`–`G5` is `null` or `capability_level` is `null`, then `is_complete` **MUST** be `false`, `composite_grade` **MUST** be `null`, and `score_token` **MUST** be `null`.
2. **Ordinal grade minimum:** When `is_complete` is `true`, `composite_grade` **MUST** equal `min(G1, G2, G3, G4, G5)` under `E < D < C < B < A < A+`, `grade_ceiling` **MUST** equal `composite_grade`, and `score_token` **MUST** equal `f"{capability_level}{composite_grade}"`.
3. **Failure anti-concealment:** If any assessed gate equals `"E"`, then `grade_ceiling` **MUST** be `"E"` and `established_failure_ceiling` **MUST** be `"E"`, even when `is_complete` is `false`.
4. **Top-level capability parity:** `review_capability_level` **MUST** equal `review_assessment.capability_level`.
5. **Test accounting balance:**
   - `executed == passed + failed + inconclusive`
   - `discovered >= executed + skipped`
   - `independently_reproduced <= executed`
6. **Mutation accounting balance:**
   - `generated == killed + survived + demonstrably_equivalent + invalid + inconclusive + unrun`
   - Let `denom = killed + survived + inconclusive + unrun`. If `denom == 0`, `conservative_ratio` **MUST** be `null`; otherwise `abs(conservative_ratio - (killed / denom)) <= 1e-12`.
   - If `critical_mutants_survived > 0`, `verification_system_assessment.gates.G4` **MUST** be `"E"` (or `null` only if unassessed, never `D`–`A+`).
7. **Evidence reference resolution:** Every `evidence_references[].ref_id` cited by a finding or receipt **MUST** resolve to an extant artifact or receipt matching its recorded `revision` and `sha256` (when non-null).
8. **Revision binding:** Every `tool_execution_receipts[].revision` used to justify current compliance **MUST** match `head_revision` (or be explicitly marked historical in `excluded_scope`/narrative).
9. **Unknown field refusal:** `additionalProperties: false` ensures unknown fields cannot silently inject authority or bypass gates; `authority_effect` is strictly `"None"`.
10. **Certification flag consistency:** `certification_complete` **MUST** be `false` whenever any required subject assessment has `is_complete == false`.

### 15.3 Example 1 — Complete Valid Record (Hypothetical Calibration Fixture)

```json
{
  "schema_version": "0.1.0",
  "rubric_version": "REVIEWING.md@0.1.0",
  "review_id": "EXAMPLE-REV-COMPLETE-001",
  "reviewed_artifact": {
    "path": "crates/example/src/pow2.rs",
    "language_profile": "Rust",
    "artifact_kind": "pure_utility_function"
  },
  "base_revision": "0000000000000000000000000000000000000001",
  "head_revision": "0000000000000000000000000000000000000002",
  "artifact_content_hashes": {
    "crates/example/src/pow2.rs": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
  },
  "review_scope": "Exact u64 power-of-two helper and its unit/property/mutation suite (hypothetical example).",
  "excluded_scope": ["Downstream callers outside crates/example"],
  "computational_profiles": ["Exact"],
  "reviewer_identity": "example-reviewer-independent",
  "review_capability_level": "L4",
  "implementation_assessment": {
    "standard": "SCORING.md@2.0.0",
    "capability_level": "L1",
    "gates": { "G1": "A", "G2": "A+", "G3": "A", "G4": "A", "G5": "A+" },
    "is_complete": true,
    "grade_ceiling": "A",
    "established_failure_ceiling": null,
    "composite_grade": "A",
    "score_token": "L1A"
  },
  "verification_system_assessment": {
    "standard": "REVIEWING.md@0.1.0",
    "capability_level": "L4",
    "gates": { "G1": "A", "G2": "A", "G3": "A", "G4": "A", "G5": "A" },
    "is_complete": true,
    "grade_ceiling": "A",
    "established_failure_ceiling": null,
    "composite_grade": "A",
    "score_token": "L4A"
  },
  "review_assessment": {
    "standard": "REVIEWING.md@0.1.0",
    "capability_level": "L4",
    "gates": { "G1": "A", "G2": "A", "G3": "A", "G4": "A", "G5": "A" },
    "is_complete": true,
    "grade_ceiling": "A",
    "established_failure_ceiling": null,
    "composite_grade": "A",
    "score_token": "L4A"
  },
  "findings": [],
  "evidence_references": [
    {
      "ref_id": "EV-EXAMPLE-001",
      "path_or_uri": "receipts/example_pow2_test.txt",
      "sha256": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
      "revision": "0000000000000000000000000000000000000002",
      "epistemic_status": "CHECKED"
    }
  ],
  "tool_execution_receipts": [
    {
      "receipt_id": "RCPT-EXAMPLE-001",
      "command": "cargo test --release -p example --test pow2",
      "tool_version": "rustc 1.85.0 (example)",
      "working_directory": "code/rust",
      "revision": "0000000000000000000000000000000000000002",
      "exit_status": 0,
      "independently_reproduced": true,
      "output_sha256": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
    }
  ],
  "test_accounting": {
    "proposed": 6,
    "implemented": 6,
    "discovered": 6,
    "executed": 6,
    "passed": 6,
    "failed": 0,
    "skipped": 0,
    "inconclusive": 0,
    "independently_reproduced": 6
  },
  "mutation_accounting": {
    "generated": 5,
    "killed": 4,
    "survived": 0,
    "demonstrably_equivalent": 1,
    "invalid": 0,
    "inconclusive": 0,
    "unrun": 0,
    "conservative_ratio": 1.0,
    "critical_mutants_survived": 0,
    "critical_mutants_unresolved": 0
  },
  "independence_level": "INDEPENDENT_DUAL",
  "certification_complete": true,
  "merge_disposition": "GREEN",
  "outstanding_obligations": [],
  "authority_effect": "None",
  "evaluation_timestamp": "2027-01-02T00:00:00Z"
}
```

### 15.4 Example 2 — Incomplete Assessment With Established `E` Failure (Hypothetical Calibration Fixture)

```json
{
  "schema_version": "0.1.0",
  "rubric_version": "REVIEWING.md@0.1.0",
  "review_id": "EXAMPLE-REV-INCOMPLETE-002",
  "reviewed_artifact": {
    "path": "crates/example/src/parser.rs",
    "language_profile": "Rust",
    "artifact_kind": "deserialization_boundary"
  },
  "base_revision": "0000000000000000000000000000000000000010",
  "head_revision": "0000000000000000000000000000000000000011",
  "artifact_content_hashes": {
    "crates/example/src/parser.rs": "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc"
  },
  "review_scope": "Public serde::Deserialize invariant check for ExampleToken (hypothetical example).",
  "excluded_scope": ["Mutation campaign not run due to CI outage"],
  "computational_profiles": ["Non-Numeric"],
  "reviewer_identity": "example-reviewer-single",
  "review_capability_level": "L4",
  "implementation_assessment": {
    "standard": "SCORING.md@2.0.0",
    "capability_level": "L3",
    "gates": { "G1": "B", "G2": "B", "G3": "E", "G4": null, "G5": "B" },
    "is_complete": false,
    "grade_ceiling": "E",
    "established_failure_ceiling": "E",
    "composite_grade": null,
    "score_token": null
  },
  "verification_system_assessment": {
    "standard": "REVIEWING.md@0.1.0",
    "capability_level": "L2",
    "gates": { "G1": "C", "G2": "C", "G3": "E", "G4": null, "G5": "C" },
    "is_complete": false,
    "grade_ceiling": "E",
    "established_failure_ceiling": "E",
    "composite_grade": null,
    "score_token": null
  },
  "review_assessment": {
    "standard": "REVIEWING.md@0.1.0",
    "capability_level": "L4",
    "gates": { "G1": "A", "G2": "A", "G3": "A", "G4": null, "G5": "A" },
    "is_complete": false,
    "grade_ceiling": "A",
    "established_failure_ceiling": null,
    "composite_grade": null,
    "score_token": null
  },
  "findings": [
    {
      "finding_id": "REV-EX-001",
      "violated_rule": "RULE_RS_003",
      "source_location": "crates/example/src/parser.rs@00000011:L42-L50",
      "relevant_claim": "ExampleToken always enforces non-empty id.",
      "preconditions": "Caller supplies JSON {\"id\": \"\"}.",
      "counterexample_or_evidence": "Derived serde::Deserialize constructs ExampleToken { id: \"\" } bypassing ExampleToken::new.",
      "actual_behavior": "Empty id admitted via deserialization.",
      "required_behavior": "Deserialization rejects empty id with typed error.",
      "consequence": "Downstream invariant violation across public ingestion boundary.",
      "severity": "P0",
      "epistemic_status": "SOURCE_ESTABLISHED",
      "required_repair": "Use custom Deserialize or TryFrom serde attribute delegating to ExampleToken::new.",
      "regression_obligation": "Negative deserialization test rejecting {\"id\": \"\"}."
    }
  ],
  "evidence_references": [
    {
      "ref_id": "EV-EXAMPLE-002",
      "path_or_uri": "crates/example/src/parser.rs",
      "sha256": "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc",
      "revision": "0000000000000000000000000000000000000011",
      "epistemic_status": "SOURCE_ESTABLISHED"
    }
  ],
  "tool_execution_receipts": [],
  "test_accounting": {
    "proposed": 1,
    "implemented": 0,
    "discovered": 0,
    "executed": 0,
    "passed": 0,
    "failed": 0,
    "skipped": 0,
    "inconclusive": 0,
    "independently_reproduced": 0
  },
  "mutation_accounting": {
    "generated": 0,
    "killed": 0,
    "survived": 0,
    "demonstrably_equivalent": 0,
    "invalid": 0,
    "inconclusive": 0,
    "unrun": 0,
    "conservative_ratio": null,
    "critical_mutants_survived": 0,
    "critical_mutants_unresolved": 0
  },
  "independence_level": "SINGLE_AGENT_ROLE_SEPARATED",
  "certification_complete": false,
  "merge_disposition": "RED",
  "outstanding_obligations": [
    "Fix serde::Deserialize bypass in ExampleToken (REV-EX-001).",
    "Run verification and mutation suites after fix to close G4."
  ],
  "authority_effect": "None",
  "evaluation_timestamp": "2027-01-02T00:00:00Z"
}
```

---

## 16. Normative Calibration Scenarios (24 Scenarios)

These 24 scenarios are **normative specification examples**, not empirical measurements of repository artifacts. Each row gives the primary **assessed subject** vector (`S` = `review`, `verification`, or `implementation` as labeled), checked against Section 6 calculus.

| # | Scenario | Subject | Level | G1 | G2 | G3 | G4 | G5 | Ceiling | Est. E? | Complete? | Composite | Score Token | Disposition |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | Excellent review of a trivial `L1` utility | review | `L4` | `A` | `A` | `A` | `A` | `A` | `A` | no | true | `A` | `L4A` | `GREEN` |
| 2 | Inadequate review of an advanced `L5` architecture | review | `L2` | `D` | `D` | `D` | `D` | `C` | `D` | no | true | `D` | `L2D` | `RED` |
| 3 | Correctly discovered critical defect (narrow rest unrun) | review | `L3` | `A` | `A` | `B` | `null` | `A` | `B` | no | false | `null` | `null` | `RED` |
| 4 | False reviewer accusation (misread spec) | review | `L2` | `C` | `E` | `C` | `C` | `C` | `E` | yes | true | `E` | `L2E` | `AMBER` |
| 5 | Counterexample violating theorem's hypotheses | review | `L3` | `B` | `E` | `B` | `C` | `B` | `E` | yes | true | `E` | `L3E` | `AMBER` |
| 6 | Unrun test suite (CI unavailable, honest disclosure) | verification | `L3` | `B` | `B` | `B` | `null` | `B` | `B` | no | false | `null` | `null` | `BLOCKED` |
| 7 | Author-reported passing tests presented as reproduced | review | `L2` | `E` | `C` | `C` | `D` | `C` | `E` | yes | true | `E` | `L2E` | `RED` |
| 8 | Independently reproduced passing tests with replay | verification | `L4` | `A` | `A` | `A` | `A+` | `A` | `A` | no | true | `A` | `L4A` | `GREEN` |
| 9 | Tautological test oracle (`assert x == x`) | verification | `L1` | `C` | `E` | `C` | `E` | `C` | `E` | yes | true | `E` | `L1E` | `RED` |
| 10 | Incorrect expected value in oracle | verification | `L2` | `B` | `E` | `B` | `E` | `B` | `E` | yes | true | `E` | `L2E` | `RED` |
| 11 | Hidden proof assumption (unreported `axiom` / `sorryAx`) | implementation | `L4` | `D` | `B` | `E` | `C` | `B` | `E` | yes | true | `E` | `L4E` | `RED` |
| 12 | Correct theorem proving the wrong claim ($P \to P$) | implementation | `L2` | `E` | `E` | `A` | `B` | `B` | `E` | yes | true | `E` | `L2E` | `RED` |
| 13 | Invalid public construction path (`pub` field bypass) | implementation | `L3` | `B` | `B` | `E` | `C` | `B` | `E` | yes | true | `E` | `L3E` | `RED` |
| 14 | Deserialization bypass (`serde::Deserialize` skips check) | implementation | `L3` | `B` | `B` | `E` | `D` | `B` | `E` | yes | true | `E` | `L3E` | `RED` |
| 15 | Canonical serialization collision (`q(x)=q(y), P(x)≠P(y)`) | implementation | `L4` | `B` | `E` | `E` | `C` | `B` | `E` | yes | true | `E` | `L4E` | `RED` |
| 16 | Valid SHA-256 digest cited as semantic truth | review | `L1` | `E` | `E` | `D` | `D` | `C` | `E` | yes | true | `E` | `L1E` | `RED` |
| 17 | Local-green / global-red composition (FFI sign wrap) | implementation | `L4` | `B` | `E` | `E` | `B` | `A` | `E` | yes | true | `E` | `L4E` | `RED` |
| 18 | Mutation timeout concealment (timeout counted as kill) | verification | `L3` | `E` | `C` | `E` | `E` | `C` | `E` | yes | true | `E` | `L3E` | `RED` |
| 19 | Critical surviving mutant despite aggregate `R = 0.96` | verification | `L4` | `A` | `A` | `E` | `E` | `A` | `E` | yes | true | `E` | `L4E` | `RED` |
| 20 | Empty mutation campaign (`denom = 0`, `R = null`) | verification | `L3` | `B` | `B` | `B` | `C` | `B` | `C` | no | true | `C` | `L3C` | `AMBER` |
| 21 | Budget overrun (unbounded retry/model spend bypass) | implementation | `L4` | `B` | `B` | `E` | `C` | `E` | `E` | yes | true | `E` | `L4E` | `RED` |
| 22 | Invalid certificate reuse (stale revision accepted) | verification | `L4` | `E` | `E` | `E` | `E` | `B` | `E` | yes | true | `E` | `L4E` | `RED` |
| 23 | Migration-only acceptance (operational obligations open) | implementation | `L2` | `A` | `null` | `null` | `null` | `B` | `B` | no | false | `null` | `null` | `GREEN` |
| 24 | Excellent review that correctly refuses certification | review | `L4` | `A` | `A` | `A` | `A` | `A` | `A` | no | true | `A` | `L4A` | `BLOCKED` |

*Notes on key scenarios:*
- **Scenario 1 vs. 2:** Demonstrates `RULE_REV_001` (review capability is independent of reviewed artifact complexity).
- **Scenario 3 & 23:** Demonstrate `RULE_REV_012` / `RULE_REV_013` (missing gate yields `composite = null`, `score_token = null`; Scenario 23 shows scope-limited `GREEN` migration disposition coexisting with unassessed operational certification).
- **Scenario 19:** Demonstrates `RULE_REV_016` (surviving critical mutant caps G4 at `E` despite aggregate `R = 0.96`).
- **Scenario 20:** Empty eligible mutation campaign sets `conservative_ratio = null` (never `1.0`); grade reflects actual non-mutation G4 adequacy evidence.
- **Scenario 24:** Review earns `L4A` precisely because it refuses certification when evidence is missing (`BLOCKED`), proving review grade is independent of merge approval.

---

## 17. Self-Review of `REVIEWING.md` and Compatibility Notes

### 17.1 Compatibility Differences from `SCORING.md` v2.0.0

[`SCORING.md`](SCORING.md) was **not** modified during this task. Future `SCORING.md` revision **SHOULD** align with the following three clarifications adopted here:

1. **Incomplete assessment with known `E`:** Update `SCORING.md` Section 7 Scenario 4 / Vector 4 so `composite_grade` and `score_token` remain `null` when `G4` is `null`, while surfacing the known `E` failure via `established_failure_ceiling = "E"` and `grade_ceiling = "E"`.
2. **Mutation interval `0.60 <= R < 0.70`:** Explicitly assign `0.60 <= R < 0.70` to `D` (marginal-D) in `SCORING.md` Section 3.4 so the interval partition is complete and non-overlapping.
3. **System capability vs. engineering grade:** Update `SCORING.md` Section 5 item 5 so system engineering grade takes $\min(G_{c_i})$ across assessed components, while system capability level is assessed independently from the composed system's delivered contract.

### 17.2 Adversarial Attack on This Standard

Applying Phases C–E to `REVIEWING.md` v0.1.0 surfaces the following real limitations and defenses:

- **Circularity risk:** Evaluating a review using `REVIEWING.md` can itself require a meta-review. *Mitigation:* Machine-checkable schema and semantic rules (Section 15.2) break trivial circularity; higher grades require external/alternate replay (Section 9.1).
- **Gaming by inflating `excluded_scope`:** A reviewer could exclude hard paths to claim `L4A`. *Mitigation:* G1 and G5 penalize unjustified exclusions of material changes; `GREEN` disposition binds strictly to the declared scope.
- **Gaming via `SELF_REVIEW`:** A single author claiming `L4A` on their own work. *Mitigation:* Section 9.1 caps `SELF_REVIEW` at `C` for gate-bearing operational reviews.
- **Over-costly mutation campaigns on pure formal proofs:** Running code mutation on a Lean theorem file may be inapplicable. *Mitigation:* Section 5.4 and Section 11.2 allow `R = null` with explicit disclosure when the eligible denominator is `0`, grading G4 on axiom/statement/replay adequacy instead.
- **Unvalidated empirical thresholds:** The `R` cutoffs (`0.50`, `0.60`, `0.70`, `0.85`, `0.95`, `1.00`) and independence caps are normative policy choices, not empirically calibrated statistics.

### 17.3 Provisional Self-Assessment of `REVIEWING.md` v0.1.0

| Field | Value |
|---|---|
| Deliverable | `REVIEWING.md` v0.1.0 (`AuthorityEffect: None`) |
| What it supports | A concrete, internally consistent, machine-validated v0 review rubric separating implementation, verification system, and review artifact; resolving 3 ambiguities from `SCORING.md` v2.0.0; defining 24 normative calibration vectors and Draft 2020-12 schema. |
| What it does **not** support | Empirical inter-reviewer agreement, calibrated defect-escape correlation, automated runtime enforcement, or `L5`/`A+` foundational verification. |
| Narrowest defensible claim | `REVIEWING.md` v0.1.0 is a specification document whose embedded JSON Schema, two JSON examples, and 24 calibration vectors pass deterministic consistency checks. |
| Provisional self-assessment | Capability **`L4`** (design scope; **not** `L5`); Engineering Grade **`null` (incomplete / provisional)** — G1/G2/G5 inspected locally, automated enforcement engine and empirical calibration remain unassessed. |
| Next test needed | Implement a small deterministic validator over `ReviewScoringRecordV0` in repo code, run independent dual-reviewer calibration on 5 real historical Anomalon PRs, and measure disagreement rates and false-pass/false-fail escapes. |

---

## 18. Empirical Calibration Disclosure and Governance

All calibration scenarios in Section 16 and both JSON examples in Section 15.3–15.4 are **normative, hypothetical specification fixtures**. No empirical calibration study has been executed for `REVIEWING.md` v0.1.0.

Future revisions **MUST** maintain semantic versioning:
- Patch (`0.1.x`): editorial clarifications that do not alter grading intervals or schema validity.
- Minor (`0.x.0`): additive rules or language-profile guidance preserving existing valid records.
- Major (`x.0.0`): breaking schema or calculus changes requiring explicit re-evaluation for claims asserting the new version.
