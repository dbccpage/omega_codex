# Alpha Engine paper change log

`AuthorityEffect: None.` Newest last.

## 2026-09-10 — v0.1 first specification

- Wrote `paper.md` as a conservative harness specification aligned with
  19L57G1's kernel, partial-Decide refusals, local-reuse hypotheses, and
  Paper 1's claim-gate refusal of `all_reality_derived`.
- Implemented an independent Python kernel and a small Lean package.
- Recorded stopped lines (heuristic search, auto-apply, bare-difference
  restart, endogenous demand, reality-engine claim) rather than carrying
  them as future work disguised as design.

## 2026-09-10 — v0.1.1 overclaim narrowings, F demonstration, local receipt compare

- Scoped the abstract's "strongest engine" to this harness's refusal to
  add ontology; dropped the unscoped reading.
- `evaluate` returns `EvalResult`. It does not emit partial-Decide
  `Tie`/`UniqueClass`/`UniqueDelta`/`None`, does not run ledger, gates,
  custody, or claim schemas, and does not record `LicenseGranted` as an
  Event. Validity and quotient replay is `apply_delta`, not `evaluate`.
- Lean `applyAuthorized` licenses one Event, not a Python delta. Printed
  theorems now include `equal_grade_supports` and the Kernel/Phases
  refusal lemmas; they are not a model of `engine.py` or sealed
  `Derivation`.
- Replaced "every checker has an injection test" with the cases
  `tests/test_injection.py` actually seeds, including the later
  AdmitForm(0), Impose OOB, iso bound, `closure_pairs(supply_enabled)`,
  conjecture-schema, and quiet FunctionGate injections.
- Added reading-F demonstration under this enumerator's two-item
  form+instance grammar. Local F μ1/μ2 class counts are this package's
  counts. Leftover collapsed pairs after a licensed (1, 2) unary need
  not be empty and are not a next demand.
- `verify.py` compares demonstration bytes to committed
  `evidence/alpha_engine_receipt.json` and writes that receipt only on
  `--regen`. A pass remains a local receipt, not 19L57G1 twelve-gate CI.

## 2026-09-10 — v0.1.2 further narrowings (refuter hits)

- Dropped "Revocation and refusal are recorded." A false license or
  `target_class < 0` returns `None` and does not write `node.license`.
  This package has no revoke API. The §1.1 thesis phrase "authorization
  cannot hide" remains a design contract, not an operational revoke log;
  the operational rule is §3.1.
- AE-REPLAY no longer treats Lean `replay_nil` as a proof of Python
  `certify`. Lean does not define `certify`.
- AE-PHASES no longer treats `proposal_record_leaves_regime` as a
  proposal-log: `recordProposal` is identity and the proposal argument
  is unused. Granted Lean `applyAuthorized` is `step?` on one Event,
  with no uniqueness check, and does not certify Python
  `apply_authorized`.
- Axiom reports are not "expected empty": Kernel and Phases printed
  reports currently use `propext`; Grades reports are empty. The printed
  census is thirty lines in `AlphaEngine.lean`, tabulated in
  `MANIFEST.md`, not the previously listed subset.
- Injection tests now include a revert/recover cycle on the five
  previously assertion-only seeds (grade inflation, missing ledger name,
  custody drift, unauthorized apply, `all_reality_derived`). That does
  not add a revoke API.
- `verify.py` `compare_or_regen` accepts an optional target path so
  drift-closed behaviour can be tested without writing the committed
  receipt. The MANIFEST axiom table was not regenerated in this run.

## 2026-09-10 — local receipt after workflow standing

The `alpha-engine-develop` standing said tests and `lake` were not
re-run in that worker. A subsequent local run of `python verify.py
--lake lake` from this directory: 76 tests OK, demonstration bytes
match the committed receipt, source pin object present at
`9b1395904259e38fe3cfb48489f396b00d406ff0`, `lake build` return code 0.
Printed axiom reports remain in `{propext}` or empty. MANIFEST was not
rewritten. AuthorityEffect: None.

## v0.2 — package rename, self-enforcing gates, and an independent Rust cross-check

The reference package was renamed `code/` → `alpha_engine/`. The old name
shadowed the Python standard-library `code` module, so `pytest` (which imports
`pdb`, which imports `code`) crashed with an `InternalError`; `verify.py` used
`unittest` and so had passed over the defect. All imports, `pyproject.toml`,
and the local `code/<module>.py` citations in this paper and the ledger were
updated; sealed `code/derivation/` and Paper 1 references were left unchanged.

`verify.py` now enforces two claims it previously only made in prose: strict
`mypy` over the package (the paper calls the code "typed"), and resolution of
every evidence name in `paper_claim_ledger.md` (`AE-LEDGER`: names resolve, not
prose certified). The ledger gate bit on its first run: it named
`lean4/AlphaEngine/Kernel.lean`, cited in this paper (§5.2) and the ledger
(`AE-SUPPLY`), which does not exist — the file is the flat `lean4/Kernel.lean`.
The citation was corrected, and two bare `engine.py`/`run.py` citations were
made into full `alpha_engine/` paths. A strict-`mypy` type error in
`alpha_engine/iso.py::class_key` (an occupancy annotation) was also corrected;
it had never been checked before this gate.

`AE-INDEP-RUST` was added: an independent Rust implementation under `engine/`
reproduces the demonstration receipt field-for-field (`cargo run -- verify`;
test `rust_receipt_matches_python_byte_for_byte`), sharing no code with the
Python package. It is a stronger form of `AE-INDEP` and, like the Lean, is
about this supplement only. AuthorityEffect: None.

## v0.2-draft — 2026-09-10 — The reasoning upgrade: branch search and dimensional lift

Implements `specs/SPEC_reasoning_upgrade.md`. New package modules:
`alpha_engine/dcnf.py` (the Declared Choice, Never Forced checker),
`alpha_engine/branch.py` (Driver A: a declared `SearchPolicy` issues the
harness's own Licenses over the retained tie set; contracts A1–A5),
`alpha_engine/lift.py` (Driver B: a GF(2) chain complex with the guarded
`AdmitCell` event; contracts B1–B5), and `alpha_engine/reasoning.py`, whose
deterministic demonstration writes a separate receipt,
`evidence/reasoning_receipt.json`, so the Rust-mirrored v0.1 receipt is
untouched. `verify.py` now compares that receipt too. Tests:
`test_branch.py`, `test_lift.py`, and `test_reasoning_injection.py`, whose
seeded defects each fail naming their contract and recover. Lean:
`lean4/AlphaEngine/Branch.lean` and `lean4/AlphaEngine/Lift.lean`, twelve
theorems within `{propext, Quot.sound}` (roster in `lean4/MANIFEST.md`).
Ledger: `AE-BRANCH`, `AE-LIFT`, `AE-DCNF`, `AE-REASONING-INJECT`,
`AE-REASONING-NOGEN`. Paper: §5.5. Not yet built: the Rust mirror of the
drivers and notebook E7.

**Lean layout correction, recorded visibly.** An earlier entry above narrowed
the `AE-SUPPLY` citation to the flat `lean4/Kernel.lean` because
`lean4/AlphaEngine/Kernel.lean` "did not exist". That correction went the wrong
way. The root imports `AlphaEngine.Kernel`, the manifest names the modules
`AlphaEngine.*`, and the build cache held `AlphaEngine/Kernel.olean`: the
modules had been flattened out of their Lake subdirectory, which made the
package unbuildable (`bad import 'AlphaEngine.Grades'`) — unnoticed because
`verify.py` runs Lake only under `--lake` and the stale cache masked it. The
three modules are restored to `lean4/AlphaEngine/` with their content
unchanged, `lake build` completes, and the citation is corrected back to
`lean4/AlphaEngine/Kernel.lean` (paper §5.2 too). AuthorityEffect: None.

## 2026-09-11 — v0.3 PR #180 synchronization, Targets X303 & X310 integration, 4-part claim hygiene expansion

- Integrated Target X303 (Bounded Operational Agency) into prose (§7) and claim ledger (`AE-AGENCY-VIABILITY`, `AE-AGENCY-LICENSING`, `AE-AGENCY-DOMINANCE`):
  - Operational agency formalized as state transitions constrained within an explicit `ViabilityEnvelope` ($V \subseteq S$).
  - Licensing firewall: actions outside the licensed action space evaluate to an unauthorized status; driver execution attempts without a license raise typed `UnlicensedActionError`.
  - Multi-criteria policy selection over Pareto frontiers with typed utility dimensions; demonstrated transitivity and cycle-freedom in finite preference graphs.
  - Supported by Lean 4 formal certificates: `viability_preservation`, `licensed_action_preserves_viability`, `pareto_dominance_transitive`.
- Integrated Target X310 (Vertical Integration) into prose (§8) and claim ledger (`AE-PIPELINE-VERTICAL`, `AE-PIPELINE-COMMUTATION`, `AE-PIPELINE-REFUSAL`):
  - End-to-end 6-stage operational pipeline (`run_vertical_pipeline`): Parse -> Typecheck -> Evaluate/Solve -> Authorize -> Audit -> Emit Receipt.
  - Canonical grand receipts schema (`x310-vertical-integration-v1`) with deterministic canonical digest computation (`canonical_grand_receipt_digest`).
  - Diagrammatic commutation audits verifying zero commutation residual ($\epsilon = 0$) across stage composition, and refusal state preservation across downstream transformations.
  - Supported by Lean 4 formal certificates: `end_to_end_commutation`, `refusal_pipeline_preservation`.
- Expanded `paper_claim_ledger.md` across all 44 claims (`AE-MINIMAL` through `AE-PIPELINE-REFUSAL`) to enforce the strict 4-part Claim Hygiene format:
  1. What it supports,
  2. What it does not support,
  3. Narrowest defensible claim,
  4. Next test needed.
- Added Cohort Progression Index to `paper_claim_ledger.md` linking claims to Cohorts 1-11 and PR #180.
- Executed strict prose watchlist audit removing unpinned forbidden terms across `paper.md`, `paper_claim_ledger.md`, and `paper_change_log.md`. AuthorityEffect: None.

## 2026-09-23 — alpha_engine hardening from the GAP-007 adversarial pass

Breaks found by GAP-007's adversarial suite (DEV-121..155, `../007_fully_governed_and_auditable_agentic_ai_systems/docs/adversarial_review/ADVERSARIAL_REVIEW.md`) and fixed here. Both demonstration receipts are byte-identical, mypy strict is clean, and the 97 alpha_engine tests pass.

- `claim_gate`: `replay_equality` refuses a missing side and cross-type equality (`True == 1`). This matches the Rust engine, whose typed fields never allowed either.
- `gates`: an empty defect never bites; `certify([])` is not a pass; a crashing or non-bool checker fails.
- `custody`: absolute pins, pins escaping the root, empty pin sets and duplicate pins are reported; `repin` refuses to escape the root.
- `refusal`: `GUARDED_WORDS` adds `free` and `equivalent` (the CODA restricted list).
- `dcnf`: NFKC folding, format-character stripping, refusal of non-ASCII letters, stem matching (`forcing`, `canonically`, ...), a blank scope is no scope, census counts must be non-negative. *Stem matching superseded the same day by `refusal.GUARDED_FORMS` (entry below).*
- `kernel`: an unknown event raises instead of being read as `Impose`; arities and arguments must be `int`, not `bool`.
- `engine.apply_authorized` also returns None for a blank granter or scope, a `target_class` outside the evaluated classes, a delta in no evaluated class, a regime that is not the replay of its history, and an `AdmissionError`. The tautological post-replay `certify` was replaced by a check of the incoming node.
- `branch`: the A2 check requires an exact `int` class index.
- `ledger`: `Claim.extra` is read-only; grades must be `Grade`.
- Not changed: `code/` (X303/X310) still fails to import against 19L57G1 `research/` at commit `cf48da0f`, and the `code` package name shadows the standard-library module.

## 2026-09-23 — review repairs (GAP-007 PR #349, `/code-review max`)

- `engine`:
  - `EvalResult` records the `bounds` it was evaluated under.
  - `apply_authorized` re-runs `evaluate` and returns None for a hand-built or edited evaluation, and for a non-string granter or scope.
  - The Rust mirror (`engine/src/engine.rs`) now carries the same checks, and the checks added in the entry above. `cargo test`: 11 passed.
- `refusal`: `GUARDED_FORMS` lists each guarded word with the forms that carry the same claim. `guarded_word_ok` and DCNF both read it. `minima`, `minimum`, `completed` and `freedom` are no longer refused.
- `dcnf`: combining marks, controls other than ASCII whitespace, and line and paragraph separators are dropped before tokenizing, so they cannot split a guarded word.
- `claim_gate`: `replay_equality` compares types at every depth (`[1]` is not `[True]`).
- `custody`: duplicate pins are detected on the resolved, case-normalized path.
- `branch.explore`: a blank justification is a `DCNFViolation`, not a mislabelled Layer-1 prune.
- `jupyter_notebooks/E4`: the licensed apply now evaluates first. Every stored output of E1 and E4 is reproduced offline.
- `paper.md` §Authorization and ledger rows AE-LICENSE and AE-TARGET-CLASS are extended in place.
- New `alpha_engine/tests/test_review_repairs.py`. 109 tests pass, and both demonstration receipts are byte-identical.

## 2026-09-23 — GAP-005..009 review repairs

- **License retyped, not made cryptographic.** `code/agency.py` `License` is an unsigned prototype
  record (granter, scope, keys); `LicensedDriver` checks key membership only. The `code/` test suites
  do not import against any pinned upstream (AE-CODE-EVIDENCE), so the HMAC upgrade was not made
  without runnable tests. `paper.md` §7.1 item 6 and §7.2 step 4 ("explicit cryptographic
  authorization token"; "bound to the SHA-256 digest of (s, a, s′)") withdrawn in place; ledger
  AE-AGENCY-LICENSE withdrawn in place with replacement.
- **One authorization contract.** §7.2 and new ledger row AE-AUTH-CONTRACT: GAP-007's
  `BridgeLicense` is the program's authorization contract; `alpha_engine.engine.License`,
  `code/agency.py` `License` and the Lean `License`/`PipelineLicense` are models or prototypes.
- **Machine paths removed.** `code/agency.py`, `code/pipeline.py`, `code/test_agency.py` and
  `code/test_pipeline.py` resolve 19L57G1 only through `ALPHA_ENGINE_SOURCE_CLONE`, then a sibling
  `19L57G1` of the git repository root, and otherwise raise an `ImportError` naming the variable.
- **Digest.** `canonical_model_digest` now covers `custom_relations` and `custom_domains`
  (sorted, tagged, JSON-safe encoding). Checked ad hoc against the pinned upstream on Python
  3.14.2 and 3.12.10 (not a committed test: the `code/` suites do not collect).
- **Lean `VerticalIntegration.lean`.** Instance-arity check added to well-formedness
  (`arity_mismatch_not_wellFormed`); `panelConsensusBool` renamed `panelQuorumBool` and documented as
  a size check; `solveLinearFeasibility` now reads `isLe`, reports feasibility only for a checked
  witness (`solve_primal_sound`) and infeasibility only for a zero-coefficient `≥` row
  (`solve_dual_sound`), and refuses the rest; Stage 5 no longer calls `tmsRevise` and discards the
  result; declared-constant receipts, `verifyReceiptChain`, `PipelineLicense` and
  `farkas_duality_soundness` documented for what they are. `BoundedAgency.lean` docstrings state that
  `isLicensed` is a definition and `License` is unchecked. `lake build`: exit 0 (Lean 4.33.0);
  census in `lean4/MANIFEST.md`.
- **Paper §§7–8 retyped in place**: new §8.4 (Lean model scope), "complete … machine-verified …
  cryptographic receipts", AGM, "cryptographically-signed" and "immutable" withdrawn with
  replacements. Ledger rows AE-AGENCY-VIABILITY, AE-PIPELINE-6STAGE, AE-PIPELINE-COMMUTE,
  AE-PIPELINE-REFUSAL retyped; new rows AE-FINITE, AE-X310-SOLVER, AE-CODE-EVIDENCE.
- **"Finite" defined** (§1.5: F-carrier, F-run, F-states, F-check); no type here is claimed finite
  in the F-states sense.
- `alpha_engine/tests`: 109 passed on Python 3.14.2 and 3.12.10 (serial, stdlib `code` pre-imported).
- AuthorityEffect: None.

## 2026-11-12 — Rust harness moved onto the shared kernel

- The Rust harness (`omega_engine/crates_rs/alpha_engine`) deleted its private `kernel.rs`
  (`Regime`, `Event`, `step`, `replay`, `certify`, the L/F genesis histories) and `observe.rs`
  (contexts, profiles, separability). It now uses `omega_wdp::primitives` for those, and for
  isomorphism (`canonical::try_find_iso`) and the candidate items (`candidate::Item`,
  `delta_events`). The two-item grammar, the measures, the three phases, the claim gate, the
  pipeline and the receipt stay in the harness. Owner's ruling: nothing keeps its own kernel,
  regime and events.
- `AE-INDEP-RUST` is unchanged in status and still holds as written: the Rust and Python sides
  still share no code, and `rust_receipt_matches_python_byte_for_byte` still passes against the
  unchanged `evidence/alpha_engine_receipt.json`. What changed is what the Rust side is: the
  receipt now also cross-checks the estate's shared kernel against this package's Python.
- §5.4 no longer says the Rust core has zero registry dependencies; it depends on `omega_wdp`.
- AuthorityEffect: None.

## 2026-11-19 — packaging removed from the architecture review

- Removed `jupyter_notebooks/`, `images/`, and `evidence/` from this directory.
  The notebooks and the phase diagram are not part of the specification.
  The committed demonstration receipt, reasoning receipt, verification
  report, and 2026-09-10 workflow standing went with `evidence/`.
- `verify.py` still writes those receipts only on `--regen` and still
  fail-closes when the demonstration receipt is absent or drifted.
  AE-VERIFY-BYTES, AE-INDEP-RUST, AE-BRANCH, AE-LIFT, AE-REASONING-INJECT,
  and AE-CODE-EVIDENCE no longer cite the removed files as resolving evidence.
- The crate copy at `omega_engine/crates_rs/alpha_engine/src/receipts/alpha_engine_receipt.json`
  was left in place. This entry does not record a new byte match.
- AuthorityEffect: None.

## 2026-11-20 - Rust citation and evidence scope

- Added resolvable Rust source and crosscheck citations; distinguished the embedded receipt from the removed harness copy.
