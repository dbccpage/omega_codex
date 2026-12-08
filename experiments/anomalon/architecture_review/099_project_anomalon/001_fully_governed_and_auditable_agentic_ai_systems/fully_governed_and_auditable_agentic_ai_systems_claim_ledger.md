# GENESIS-007: Fully Governed and Auditable Agentic AI Systems: Bounding LLM Proposal Engines via Discrete Deformation Traces and Fail-Closed Verification Gates — Claim Ledger

AuthorityEffect: None. Version v2.2.0, 2026-11-20.

This consolidation-edition ledger is kept at range granularity: each unified range below maps a block of source ledger rows, in source order, to unified IDs of the form `<PFX>-<FAM>-<NN>`, and every source row keeps its original ID as the alias `<SourceKey>:<OriginalID>`. The verbatim source ledgers are preserved under `docs/provenance/<SourceKey>/`. Per-row expansion and `claim_alias_map.yaml` follow with the in-place typing pass. The design's redirect stubs were not kept: by the owner's decision of 2026-09-23 the ten source directories are removed outright, and their last self-contained state is git custody at commit `4435cbc0`. Where the text below mentions a stub, read that custody commit.

## Core rows GOV-01…08 (verbatim from v1.2.0; retyped by Appendix A of the paper)

| Claim ID | Proposition / Invariant | Required Premises | Evidence & Limitation |
| :--- | :--- | :--- | :--- |
| `GOV-01` | Candidate proposals under Prime -1 carry zero execution authority | Status `proposed_only` enforcement | Proved by role boundary & gate test |
| `GOV-02` | Intake adapter detects ungrounded loci and rejects with `REFUSED_UNGROUNDED_LOCUS` | Static locus verification | Verified in Python test suite |
| `GOV-03` | Discrete cochain state transitions are strictly governed by DDA 8-letter alphabet | Cochain exterior calculus | Monograph and Python solver theorems |
| `GOV-04` | Admitted-step verification does not consult the proposing LLM | Python intake gates and exact-rational solvers | Lean records a status-identity lemma (`untrusted_proposal_not_admitted`); it is not a kernel oracle for the Python perimeter |
| `GOV-05` | Execution tape is tamper-evident under cryptographic hash chaining | SHA-256 collision resistance | Verified in Python test suite |
| `GOV-06` | Finite termination under $\mathsf{CanContinue}_n$ anti-cheat halting | Bounded budget and lookback progress checks | Mathematical induction & test assertions |
| `GOV-07` | Terminal green is strictly scoped to local domain; universal authority is barred | Scope-fenced terminalization predicate | Refusal of un-scoped global claims |
| `GOV-08` | External promotion requires explicit human authorization | Human-promotion firewall gate | Blocking preflight checks |

## Unified row map

| Unified range | Aliases (in order) | Typing carried / changed |
|---|---|---|
| GOV-01…08 | GAP-007 GOV-01…08 | retypes of section 3.2 (context section 6.1) |
| GOV-09 | new (cross-ref FOC-010:C13) | Λ admitted, not licensed; conflict with Woland `DDA-L-01` recorded |
| GOV-10 | new | "`δ¹R ≠ 0`" WITHDRAWN in place → Φ₁(h) > 0 (trivial closure) |
| GOV-11 | new (≡ PO034-05) | GAP-007 section 1.2 blind-spot criterion = master soundness; evidence GOV-CA-05 |
| GOV-12 | new (FOC-034 L102, L453) | exact-ℚ oracle wording vs float LP within `lp_tolerance`: priced; worked instances EXACT-COMPUTED (T8 tests), the rest NUMERIC; OPEN for general inputs |
| GOV-13 | new | Stage 4 oracle output type = `𝒞(s;G,𝓜)` of GAP-008 (DEFINITION, interface) |
| GOV-14 | new | Stage 3 DDA-letter concordance E/R/Λ/M/T (DEFINITION, interface; includes the N-08 E retype) |
| GOV-15 | new (2026-09-23) | One authorization contract: `BridgeLicense` in `code/governed_alpha/pipeline.py` (HMAC-SHA256 over granter, evaluation digest, scope, nonce; evaluation digest covers the run nonce; single-use (granter, nonce); registered granter). GAP-006 `alpha_engine.engine.License`, GAP-006 `code/agency.py` `License` and the GAP-006 Lean `License` / `PipelineLicense` are models or prototypes, not authorization (GAP-006 AE-AUTH-CONTRACT). EXACT-COMPUTED behaviour: `code/tests/adversarial/test_adv_e_authz.py` |
| GOV-16 | new (2026-09-23) | `LOCAL_GREEN_FOR_SCOPE` from `GovernedAlphaPipeline.promote` asserts a verified, replay-equal tape with at least one licensed commit and no recorded negative gluing defect. Tape-only when `required_handoffs` is empty (a commit with no composition sample promotes); with `required_handoffs`, one named sample per declared handoff is required. Not a coverage claim over unsampled handoffs. EXACT-COMPUTED: `code/tests/test_promotion_scope.py` |
| GOV-DB-01…33 | PO-002:G-A1…A5, G-B1…B5, G-C1…C5, G-D1…D5, G-E1…E6, G-F1…F7 | as ledgered; stale section refs repaired in the ledger; `PL-001G-2` kept as an unresolved ID (GOV-OBL-04) |
| GOV-CA-01…10 | PO-002:PO034-01…10 = PO-034 ledger (bare `PO034-xx` too) | 01, 02, 04, 05 LEAN-PROVED (axioms per the regenerated census; 05 is a definitional equivalence over pointed types with no subspace, kernel or rank content and does not establish detector adequacy, DetectorAdequacy OPEN per GOV-OBL-01, noted 2026-09-23); 03 LEAN-PROVED per summand + CONDITIONAL for the Σ_b sum; 05 Python-evidence claim WITHDRAWN (no kernel computed); **06 CONJECTURE** (was PROVED/ANALYTIC); 07 STANDARD external theorems instantiated + EXACT-COMPUTED formulas; 08 synthetic fixture; 09 synthetic fixture, Lean is a field projection; 10 POLICY with the A6 conflict noted |
| GOV-CA-11, 12 | PO-002 L656 (sentence 2); PO-002 L846 | INFORMAL ("insurmountable"; iff over a conjunction) |
| GOV-CS-01…08 | FOC-034:C1, C2, C9, C10, C11, C12, C13, C14 | C10 Lemma O1 CONDITIONAL-IMPORTED, source unresolved; C12, C13 OPEN (PL-015-1 proposed, unregistered); C14 OPEN (three Rust modules absent) |
| GOV-CS-09 | FOC-035:C13 | POLICY RULE ("a certificate is not authority"); DetectorAdequacy OPEN |
| GOV-CS-10 | FOC-034 changelog v4.0 sentence (L700–L702) | WITHDRAWN (it asserted the negation of its source); quoted verbatim |
| GOV-ID-01…03 | PO-002 (Paper 002 / 001G); PO-034 ("Paper 2", custody `3e9918a4` = `41dc032f^`); FOC-034 (Paper 015, Zenodo 20212999; "Paper 000" = register PAPER 006) | identity |

## Open obligations (carried, never dropped)

- **GOV-OBL-01.** DetectorAdequacy for oracle outputs, plus extraction repair-compatibility (PL-015-1,
  proposed, unregistered).
- **GOV-OBL-02.** **DISCHARGED 2026-09-23:** `lean4/AXIOM_REPORT_CompositionalAssurance.txt` is committed with all 24 declarations censused; the text below is kept as written. Commit the regenerated `AXIOM_REPORT_CompositionalAssurance.txt` for all 24
  declarations. The scratch census of 2026-09-22 (Lean 4.34.0, bytes identical to HEAD) recorded:
  - 17 declarations with no axioms;
  - `sample_identity`, `sample_identity_step`: `[propext, Quot.sound]`;
  - `carrier_collision_blocks_quotient_descent`: `[Quot.sound]`;
  - `epk_factorization_under_G3`, `epk_residual_decomposition`, `epk_residual_zero_iff_defect_zero`:
    `[propext]`.

  The abstract's Lean sentence depends on this obligation.
- **GOV-OBL-03.** A noisy-observation model for GOV-CA-06, or it stays a conjecture.
- **GOV-OBL-04.** `PL-001G-2` is an unresolved ID.
- **GOV-OBL-05.** The `𝒜_cert` slot is undefined.
- **GOV-OBL-06.** Woland `sys.path` import in `dda_solver_tool.py`, declared in the README.
- **GOV-OBL-07.** Upstream `DDA-L-01` "Licensed" retype (follow-up PR).
- **GOV-OBL-08.** The Lemma O1 source is unresolved in the tree.
- **GOV-OBL-09.** GOV-05 needs an independently held head hash; GOV-06 lookback and loop detection
  are absent.
- **GOV-OBL-10.** Re-execute the reviewer notebook. Its stored outputs contradict the code.

## Typed-status vocabulary

**Unified ID** = `<PFX>-<FAM>-<NN>`:
- `PFX` ∈ {`GOV` (GAP-007), `CERT` (GAP-008), `REP` (GAP-009)};
- `FAM` is a 2–4-letter family;
- `NN` has two digits, assigned in source-ledger order, never reused.

GAP-007's existing `GOV-01…GOV-08` are kept verbatim as the core family, and new core rows continue
at `GOV-09`. `<PFX>-OBL-NN` rows are open obligations and `<PFX>-ID-NN` rows are paper identities.

**Aliases.**
- Every source row gets exactly one unified ID and keeps its original ID as a source-qualified
  alias, `<SourceKey>:<OriginalID>`. Unique IDs (`PO034-xx`, `PO-010-Cn`, `GTFOC-3`) are also listed
  bare. Legacy identities are added as extra aliases (for example `Paper016:C1`, `ER-002:C1`,
  `FOC-007:C5`, `FOC-008:C6`, `FOC-005:C5′`, `P017-H6`).
- Packaging-only body IDs become aliases of `-ID-` rows: PO-001 `GTOC-GB1`, `PO-000` and `PO-001`;
  FOC-038 `FOC-006`, `FOC-007` and `FOC-011`; FOC-011 `FOC-008`.
- Per-row alias maps and redirect stubs do not ship in this consolidation edition. The ranges above
  and immutable custody at commit `4435cbc0` preserve the present mapping. A future in-place typing
  pass must add the maps before an alias bijection can be claimed. GAP-007's `verify.py` checks only
  source-ID coverage at range granularity.

**Typed-status vocabulary → program crosswalk.**
- LEAN-PROVED(name; axioms; scope) → `PROVED_LEAN4`, for built modules only.
- EXACT-COMPUTED(test; interpreter) → `EXACT_PYTHON`.
- NUMERIC-REPLAY(float; tolerance) → `NUMERIC`.
- These map to new column groups: PROSE-PROVED[-CONDITIONAL + H…]; CONDITIONAL-IMPORTED(source;
  resolvable?); STANDARD + citation; CONJECTURE; WITHDRAWN(date; reason); INFORMAL / INTERPRETIVE;
  DEFINITION; OPEN; DEFERRED; CITED-LEAN-UNVERIFIED; WORKED EXAMPLE; PACKAGING.
- OBSTRUCTION → `STRUCTURAL_OBSTRUCTION`.
- POLICY RULE / SCOPE FENCE / NON-CLAIM → `METHODOLOGICAL_REFUSAL`.
