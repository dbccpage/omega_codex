# Change log — Discrete Deformation Calculus

Version history lives only here, not in the manuscript or the ledger.

**Atlas ID:** `ANA-080-DDC`
**Canonical manuscript:** `paper.md`
**Paper key:** `finite_obstruction_calculus/021_discrete_deformation_calculus`
**Source ID:** `SRC-FOC-021` · **Legacy IDs:** `oe_010_dda_trace_calculus`, `OE-010`

## 2026-12-27 — Atlas manuscript, change log, and claim ledger consolidation (v1.0.3)

- Merged `discrete_deformation_calculus.md` (v1.0.3, 2026-10-03) into `paper.md`,
  replacing the superseded v0.1.0 body while preserving provenance metadata and
  adding Part II claim-ID and Appendices cross-reference tables.
- Merged `discrete_deformation_calculus_change_log.md` into `paper_change_log.md`,
  preserving all v0.1.0–v1.0.3 entries alongside the v0.1.0 extraction provenance
  and "Explicitly NOT done" notes.
- Reconciled `paper_claim_ledger.md` with every claim in `paper.md`,
  `chapters/01`–`08`, and `docs/appendices.md`, checking Lean 4 declarations
  against `lean4/axiom_report.txt` and Python test bindings against `code/tests/`.
- Updated relative links in `chapters/01`–`08`, `docs/appendices.md`,
  `docs/quick_start.md`, `docs/study_guide.md`, and
  `scripts/build_paper_artifacts.py` from `discrete_deformation_calculus.md` to
  `paper.md`.
- Deleted the now-redundant `discrete_deformation_calculus.md` and
  `discrete_deformation_calculus_change_log.md`.
- Inlined all eight Part II letter chapters (`chapters/01_e_exact_repair.md`–
  `chapters/08_t_terminalization.md`) verbatim into `paper.md` under Part II
  (`## Chapter 1`–`## Chapter 8` with `{#chapter-1}`–`{#chapter-8}` anchors)
  and updated the Part II summary table links to `#chapter-1`–`#chapter-8`.
- Updated `paper_claim_ledger.md` Table 4 to reference the inlined
  `paper.md#chapter-1`–`paper.md#chapter-8` sections and exact chapter
  theorem/proposition locations (and added
  `test_automaton.py::test_engine_checks_less_than_the_paper` to `DDC-E-03`).
- Updated `scripts/build_paper_artifacts.py` to assemble from `paper.md`
  without a separate `chapters/` directory.
- Deleted `atlas/ANA-080-DDC/chapters/`.

## [1.0.3] — 2026-10-03

- Refuse float, Boolean and negative diagnostics in finite-lift rows and
  endpoints; require actual Boolean row flags and snapshot the row sequence
  even through direct construction. Xi primary diagnostics use the same exact,
  nonnegative domain as `State`.
- State that the auxiliary finite-lift ledger checks adjacency and declared
  flags, rather than executing external Rust certificate methods. The DDC
  abstract step laws and all 61 Lean theorem sources are unchanged.
- Distinguish a forest representative's recorded norm from the minimized
  quotient distance, with an exact K4 counterexample and regression test.
  Make Proposition 3.2's attainment argument explicit and narrow the rewriting
  logic comparison to an integration proposal.
- Add a study guide with worked solutions, counterexamples and an assessment rubric; improve both notebooks.
- Use the current `pymupdf` import for PDF comparison; rebuild publication
  identity, PDF, manifests and the standalone archive.
- Retire claim ledger, claim maps, Landau quiz, and internal review documents from the public package.
- Repair the TeX semantic normalizer in `verify_deposit.py` to structurally reconcile
  Pandoc <= 3.1 through >= 3.7+ writer conventions (heading hypertarget wrappers,
  internal link macros, table columnwidth vs linewidth metrics, and environment brackets).
- Complete fresh Lean v4.34.0 compiler build and axiom census (61 theorems within whitelist),
  and complete fresh `nbclient` notebook-kernel replays with stable cell IDs and Windows UTF-8
  execution environment. All full-gate checks pass cleanly.

## [1.0.2] — 2026-09-30

- Bidirectional synchronization with governance contracts under
  `omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/discrete_deformation_algebra/`:
  - Upgraded 12 governance contracts to canonical 8-letter alphabet $\mathcal{A}_{\mathrm{DDC}}$,
    Laws 1–8, Merkle step-receipt chaining, FSM states, and 4-axis separation.
  - Implemented contract-mandated secondary metric $\Xi$ tie-breaker precondition
    (`XiTiePrecondition`, `XiTieBreakCertificate`, `evaluate_xi_tie_break`) in
    `code/ddc/residual_projection.py`, enforcing that $\Xi$ is admissible only under
    strict primary diagnostic equality ($\Phi_{1,A} = \Phi_{1,B}$ and $\Gamma_{2,A} = \Gamma_{2,B}$).
  - Implemented contract-mandated `FiniteLambdaStep` and `FiniteLambdaLedger` with
    chained sequence validation (`require_chained`) in `code/ddc/structural_lift.py`
    (enforcing L-DDA-44 and L-DDA-45).
  - Added unit test coverage for $\Xi$ tie-breaking and `FiniteLambdaLedger` invariants.
  - Documented resolution of comparison gaps (R-DDC-02 through R-DDC-05) in governance contracts.

- Corrected exact certificate validation, matrix shapes, cycle domains,
  immutable carrier/ledger data, trigger validation and terminal input guards.
- Added optional carrier-bound replay, independent tape checkpoints, and an
  explicit continuation-facts guard. Abstract Lean witness flags remain hypotheses.
- Completed the Hodge existence argument; corrected dual-flow support,
  face-attachment hypotheses, quotient versus diagnostic preservation and
  CREDIT necessity. Identified the historical runtime comparison model.
- Repaired standalone checksums/ZIP verification, path and symlink rejection,
  cache pruning, bounded test/mutation execution, notebook replay and PDF checks.
- Synchronized the publication identity, removed internal review scaffolding,
  and rebuilt the source-derived publication and archive.

## [1.0.1] — 2026-09-26

Historical runtime synchronization note. These outside-package claims were
not established by the deposited comparison model; current Rust conformance
requires a separate pinned audit.

### Residuals discharged

- The earlier note reported R-DDC-02 through R-DDC-05 discharged in engine runtime (OEv1-rc PR5):
  - `E` checks exact class before repair in `op_verification.rs`.
  - `R` fixes $\Gamma_2$ in `op_verification.rs`.
  - `C` enforces Law 8 (monotonic carrier restructuring without scope laundering) in `op_verification.rs`.
  - Laws 3–6, refusal vocabulary, and detector adequacy checked at step level in `op_verification.rs`.
  - Exact rational trace representation in `dda_trace.rs`.
  - Native actions `ddc_verify_tape`, `prime_admit`, and `prime_replay_decide` added to `omega_symbol_game::invoke`.

## [1.0.0] — 2026-09-26

One deposit: the monograph plus eight letter chapters, one Lean package and
one code package. Residual R-DDC-01 (new mathematics) is discharged here.

### Consolidation

- The eight letter sub-papers (`ddc_exact_repair`, `ddc_residual_projection`,
  `ddc_context_exposure`, `ddc_integration`, `ddc_structural_lift`,
  `ddc_descent`, `ddc_typed_refusal`, `ddc_terminalization`, each v1.0.0 of
  2026-09-21) became `chapters/01`–`08` by `git mv`. Their modules moved to
  `code/ddc/` with names kept, their tests to `code/tests/`, and their Lean to
  `lean4/Ddc/`. Their ledgers, change logs and READMEs were folded into the root
  files; sub-paper claim IDs `DDC-<letter>-nn` are kept.
- The identity is fixed as paper key
  `finite_obstruction_calculus/021_discrete_deformation_calculus`, slug
  `discrete_deformation_calculus`. The first draft's front matter said v0.1.0 and
  `oe_010_dda_trace_calculus`, and its ledger said v0.2.0 and
  `010_dda_trace_calculus.md`.

### Mathematical corrections

- §23.1 state machine: the classes were swapped (`ActiveClosureFailure` tagged
  $\Phi_1 > 0$, `ClosedResidual` tagged $\Gamma_2 > 0$), and `ExactClass` was not
  a canonical class. Replaced by the FOC classes and the driver of §12.
- E is the exact part, not the co-exact part (DDC-E-01). The sub-paper's
  "residual invariance" became the gauge-invariance theorem DDC-E-03. The
  idempotence claim is restated at the defect level (DDC-E-05).
- R handles any finite graph, with one coordinate per independent cycle
  (DDC-R-06), and the Hodge split has three parts, not two (DDC-R-01).
- I chains every letter, I included; the sub-paper's letter set omitted it.
- Λ states the Law 4 trigger. DDC-TAPE-09 is the restriction theorem: when
  restriction along a complex extension commutes with $d_0$, exactness of the
  lifted residual implies exactness before the lift. The tape law for Λ does
  not add that check.
- M: one closed refusal vocabulary. The ungrounded locus is an intake refusal,
  not an M reason (DDC-M-02).
- T states the nine-conjunct `CanContinue_n` of the engine; an out-of-budget
  open obstruction routes to M instead of a terminal verdict; every terminal
  receipt records the unlicensed authority terminal (GTLA-T9).
- Demo 5's lawful tape ends in T (`D·I·T`). Demo 2's `C·R·M·T` is an unlawful
  falsifier (`T` cannot seal $\Gamma_2 > 0$), and Demo 4's `C·M·T` is unlawful
  under a blind detector.
- The eight candidate laws are restated as step and control laws that refine
  the engine's `op_verification::verify_step`; Law 7 now requires `E` to
  discharge from an exact class, and Law 8 makes `C` monotone.

### New mathematics (R-DDC-01)

- The tape automaton (Definition 10.1), in Python (`code/ddc/automaton.py`)
  and Lean (`lean4/Ddc/Law.lean`).
- Lean theorems, 61 in all, within {`propext`, `Quot.sound`}. They include
  composition, terminal and refusal absorption, well-typed steps, no authority,
  paper-refines-engine, no free decrease, open obstructions needing a priced
  move, and the CREDIT theorems. "CREDIT" is only a mnemonic for C·R·E·D·I·T;
  an exact start and booked descent are necessary; all six step laws must hold.
- Exact $\Phi_1$ by spanning-forest enumeration (DDC-TAPE-11) and the Hodge
  reading of the FOC classes (DDC-TAPE-10).

### Repairs

- Three truncated sentences completed (monograph lines 49, 251 and 319 of the
  first draft).
- Fourteen dead relative links removed. Claims whose evidence pointed at files
  that exist nowhere in the repository (`ddc_hodge_solver.py`, `test_models.py`,
  `demo_calculus_ddc.py`, `docs/ddc_letter_residual_typing.md`,
  `code/ddc_tape_generator.py`, `code/minimal_complex_spectral_sequence.py`,
  `code/test_dda_trace_calculus.py`) are now bound to code in this package or
  typed as open.
- The sub-paper `ExactRepair` Lean file used Mathlib (`abel`, `AddCommGroup`)
  without declaring it and could not build; it was re-proved in core Lean.
- The Newton–Leibniz example is exact over $\mathbb{Q}$ (45, 5, 50); the pasted
  receipt hash of the first draft is replaced by one computed and pinned by the
  tests.
- Section titles are real Markdown headings. The obsolete "runtime-monograph
  insertion" list was dropped. The SciSpace prompt and research packet were
  condensed into Part IV.

### Certificate and scope corrections

- Added the exact dual flow in `cochain.phi1_certificate`.
- Runtime comparison is confined to the deposited abstract laws.
- Rational optimization and Hodge decomposition retain written proofs; their
  full Lean mechanization is open.

### Package

- `code/ddc/` (stdlib and `fractions` only) with tests at 100 % line coverage,
  and `scripts/mutation_audit.py` (18 of 18 law mutations killed).
- `lean4/` (core Lean v4.34.0, no Mathlib), with `scripts/lean_census.py` and
  `lean4/axiom_report.txt`.
- `verify_deposit.py`, `docs/`, notebooks, PDF, citation and Zenodo metadata,
  checksums and the deposit archive.
- Licences: text CC BY 4.0 (`LICENSE`); code PolyForm Noncommercial 1.0.0 with
  the Required Notice (`LICENSE-CODE`). Earlier versions of these files had no
  licence file.

## [0.2.0] — 2026-07-28 (ledger only)

- Claim typing applied to OE010-01 to OE010-13 by the improver pass; adversary
  pass recorded. Evidence cells cited files that were never in the package.

## [0.1.0] — 2026-07-28

### Extraction from master archive (no authored mathematics)

- Body extracted byte-faithfully from `008_omega_engine_master.md` lines
  15594–16804 (master state 21,966 lines). Frontmatter, provenance header and
  evidence fence authored; companion ledger and change log created as stubs.
- Canonical path at extraction: `008_engine_runtime/oe_010_dda_trace_calculus.md`
  (series position: `OE-010`).
- CANONICAL of duplicate D3. Master Chapter 3 §15 (3334–4561) and Chapter 8
  (11749–11815) are superseded; Chapter 8 was already an absorption note. Binds
  `omega_dda_emitter.rs`, `_demos/runtime/dda.py`, `_demos/runtime/dda_demos.py`.

### Explicitly NOT done (at v0.1.0 extraction)

- No claim typing (`/paper-improver` not run).
- No adversary pass (`/paper-adversary` not run).
- No proof or Lean sign-off.
- No claim status was created, upgraded, or invented. Extraction is packaging only —
  it discharges no `MSTR-OPEN-*` and no `PL-*` obligation.
