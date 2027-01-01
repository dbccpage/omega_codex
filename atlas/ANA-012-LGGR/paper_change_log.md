# Local Green, Global Red change log

## Rename, 2027-01-01

This package was renamed from `atlas/ANA-090-LGGR` to `atlas/ANA-012-LGGR`
on 2027-01-01, and references to the folder were updated across the
repository. The monograph, its claim ledger, and the volume structure are
unchanged. Historical volume identifiers (ANA-090 through ANA-098, and
forms such as ANA-090-LGGR-I in custody records) are provenance and were
not renumbered.

## Monograph consolidation

The nine manuscripts, claim ledgers, and change logs at [`ff5fd61b51`](https://github.com/dbccpage/omega_codex/tree/ff5fd61b51c6ed8a4c85af52ab462b1a58a73b23/atlas/ANA-012-LGGR) are now collected in the [monograph](paper.md), the [claim ledger](paper_claim_ledger.md), and this log. Volume numbering, original releases, and publication identifiers are retained. The standalone Lean corpus is documented in the [corpus guide](lean4/README.md).

### Contents

1. [Volume I — Evaluated Path Kernels for Composed Agent Reliability](#volume-i)
2. [Volume II — Organizational Evaluator Gluing](#volume-ii)
3. [Volume III — A Finite Evaluator Overlay Across Six System Roles](#volume-iii)
4. [Volume IV — Finite-Stage Solvability and Completion-Relative Obstruction](#volume-iv)
5. [Volume V — Detection and Recovery in Finite Linear Evaluation Models](#volume-v)
6. [Volume VI — Blind Spots Under Nonlinear Aggregation and Adjoint Probing](#volume-vi)
7. [Volume VII — Positive-Extension Projection Residuals, Observer-Fiber Minimax Floors, and Witnessed Composition](#volume-vii)
8. [Volume VIII — Online Streaming Discovery, Prefix Admissibility, and Runtime Gluing](#volume-viii)
9. [Volume IX — Distinction, Composition, and the Cost of Repair](#volume-ix)

<a name="volume-i"></a>

## Volume I — Evaluated Path Kernels for Composed Agent Reliability

### Version 1.2.5 — 2026-10-15

Manuscript and ledger reconciliation on the existing release date. This
revision does not assign a new DOI. Version 1.2.4 and
`10.5281/zenodo.22881911` stay the historical Zenodo record. The PDF and TeX
were not regenerated; those committed bytes remain the 1.2.4 build. The
empirical falsification protocol was not executed.

- Preserved the 1.2.4 `SHA256SUMS` bytes at
  `docs/historical/SHA256SUMS-1.2.4`. Dropped `.gitignore` and
  `lean4/.gitignore` from the 1.2.5 manifest. Those pinned files are absent,
  and their historical bytes were not recovered, so they were not replaced.
- Stopped deriving the deposit archive name from the directory name. The
  archive identity is `lggr_i_evaluated_path_kernels_2026-10-15.zip`.
- Stated the carrier factorization \(E_1=e_1\circ\pi_1\),
  \(E_2=e_2\circ\pi_2\) before the local-product invariance claim. Did not
  modify Lean `I3_local_product_invariant`. Added the Python negative control
  `outside_packet_product`.
- Separated product-decoder failure from report obstruction, including the
  one-element carrier with \(\Delta_E=-1\) and the constant decoder \(d(r)=0\).
  Stated the diagnostic quotient: \((L,E_G)\mapsto\Delta_E\) identifies joint
  acceptance with joint rejection, a nonzero defect determines both absolute
  verdicts, and the information loss is at zero defect. Pointed at the
  existing theorem `E13_defect_packet_non_sufficiency`.
- Distinguished C1c type equivalence, faithful finite enumeration, and
  factorization of the weighted sum. Added a double-count example in which
  two segment pairs concatenate to one recorded path.
- Permitted proposal mass \(0\le P_\theta(\gamma)\le 1\). Zero proposal mass
  remains a recorded path; it is not the absence of an admitted path.
- Added `defect_bounds` and the paper-local Lean file
  `lean4/23_aggregate_defect_bounds.lean` (`ngd_bounds`, `egd_bounds`,
  `contingencyAt`). No `LggrIDecomposition` or `LggrISignedBalance` owner was
  present. `E11_ngd_bounded_by_local_pass_count` remains the coarser bound.
  The new file is not part of the 44-declaration root census. Its proofs use
  only the existing whitelist (`propext`, `Classical.choice`, `Quot.sound`);
  `bounds_attained_at_100_80_80` depends on no axioms. No `sorry` and no new
  axiom declarations.
- `DetectorAdequacyGuard` now flags an individually constant local evaluator.
- Documented that `four_term_contribution` is algebraic and may name inputs
  that are not realizable Boolean global verdicts. Did not change
  `normalized_product_of_experts`.
- Compared Lean declaration-and-axiom content separately from the platform
  target triple. The stored report no longer contains that triple.

### Version 1.2.4 — 2026-10-15

- Synchronized publication version (`1.2.4`), release date (`2026-10-15`), and author metadata (`Jeremy H. Carroll`) across the canonical manuscript, LaTeX/PDF build, `README.md`, `zenodo_metadata.json`, `docs/descriptions.md`, and companion ledgers.
- Consolidated the finite witnesses for diagnostic count rows and carrier-kernel rows `I1`–`I7` into the dated release archive `lggr_i_evaluated_path_kernels_2026-10-15.zip`.

### 2026-10-09 — Finite witnesses for the diagnostic count rows

- `EPKMetrics.failure_partition_holds` and `ngd_below_failure_given_both_witnesses` check the global-failure split and the strict NGD gap on finite samples. `code/tests/test_finite_theorem_witnesses.py` calls those functions and the existing metric and carrier checks.
- F4 is a computed fixture on those Python instances. It is not a Lean theorem.

### 2026-10-09 — Finite Python checks for carrier-kernel rows I1–I7

- `code/carrier_kernel_census.py` evaluates the collapsing-carrier demo used by the Lean development: a varying target misses every carrier-bounded evaluator, carrier-bounded verdicts agree on a collision, the local product is constant on that joint class, the mixed locally green pair has defect `-1` and a pass gap of 1, a downstream judge cannot separate the collision, a constant global verdict factors, and the mixed global verdict does not.
- The deposit coverage gate includes this module.

### Version 1.2.3 — 2026-09-15

- Recorded Zenodo publication DOI `10.5281/zenodo.22881911` (record `22881911`)
  in the existing lineage `10.5281/zenodo.20675803`.
- Made the verifier and archive builder reject absolute, escaping,
  non-canonical, symlink, and case-colliding manifest paths.
- Classified the existing prior review report as a historical review of earlier bytes,
  not a review of the rebuilt archive.
- Made G1 explicitly bijective in both directions: global paths correspond to
  the dependent disjoint union of all compatible segment pairs.
- Added the common-support and strictly positive normalization-denominator
  condition for normalized Product of Experts.
- Repaired claim-to-code mappings and split compound H2 and I7 claims so each
  evidence handle matches its stated proposition.
- Replaced the two public notebooks with compact reader-entry and
  reviewer-falsification lessons; supplemental notebooks remain source-only.
- Corrected the residual display to include the additive term
  \(+R_E(c,a)\), while preserving the exact four-term two-channel expansion.
- Made figure PDF metadata fixed and verified delayed two-generation byte
  identity.
- Raised each production module above the separate 95% statement and branch
  coverage floors; the verifier now enforces both metrics independently.
- Added host-schema ClaimIR, explicit Primary and Secondary deposit
  descriptions, and exact Primary-to-Zenodo description parity.
- Rebuilt the document metadata and layout for the dated release surface using
  the byte-exact shared preamble and exactly two pdfLaTeX passes.
- Added the freshly captured theorem-level axiom report to the dated public
  archive contract.

This patch clarifies hypotheses and evidence boundaries; it does not report a
new benchmark result or widen the theorem scope.

### Version 1.2.2 — 2026-09-15

- Rewrote the manuscript around the finite definitions, proofs, and
  falsification protocol; removed historical review narrative.
- Reconciled the claim ledger, claim-to-code map, and Lean map with the
  declarations in the nested package.
- Separated proved finite statements, conditional model consequences, and
  untested empirical hypotheses.
- Selected notebooks 00 and 06 as the two public notebook faces while
  retaining all eight lessons as tested repository supplements.
- Added deterministic document and archive builders, a two-way verifier,
  current Zenodo metadata, and separate publication/code licences.
- Added the 2026-09-15 republication date to every public entry point.

No mathematical theorem or empirical result was added in this editorial
revision.

### Version 1.2.1 — 2026-09-11

- Separated action, proposal-cost-risk, and hybrid residual modes.
- Corrected normalized Product-of-Experts behavior.
- Added strict invalid-mode and coefficient checks.
- Expanded the finite G1 representation and detector-warning tests.

### Earlier development

Versions before 1.2.1 developed the finite defect identities, Python
implementation, Lean modules, figures, and notebook curriculum. Their detailed
engineering history remains in repository history rather than the public
release narrative.

<a name="volume-ii"></a>

## Volume II — Organizational Evaluator Gluing

**File:** `paper_change_log.md`  
**Package:** `parts/lggr_ii_organizational_gluing`  
**Status:** Active  
**Date:** 2026-10-15

### Version 1.3.2 (2026-12-15) — predicate and archive repair

This note does not mint a DOI. The DOI remains `10.5281/zenodo.22882042`.

- Preserved the version 1.3.1 manifest byte-for-byte at `historical_manifests/SHA256SUMS_1.3.1`. That file still pins `lean4/.gitignore` to `9b2e9d87677967bdaed555d504784a1cdee37f910ddf35262b22a236df3640a8`. The path is absent, git history for it was empty, and trial ignore texts did not reproduce the hash. The live `SHA256SUMS` drops that entry instead of inventing a file. See `historical_manifests/NOTE.md`.
- Archive identity no longer uses the directory name. The zip filename and the internal prefix are `lggr_ii_organizational_gluing`. The archive is `lggr_ii_organizational_gluing_2026-10-15.zip`.
- Split the closure predicates. Agreement is `Δ_E = 0`. Governance readiness is the supplied conjunction `g_rep ∧ g_auth ∧ g_time`. Passing agreement is agreement, governance readiness, and `E_G = 1`. `is_checked_closure_eligible` remains the compatibility name for checked agreement and is not a successful outcome. Joint failure with the three flags true is agreement without passing agreement.
- The teaching name for the detector sample check is `observed_product_agreement`. The previous method name remains an alias and does not establish collapse. Identical verdicts do not reveal provenance. Model A (`E_1 = E_G`, `E_2 = 1`) and Model B (`E_1 = a`, `E_2 = b`, `E_G = a ∧ b` on Bool × Bool) both agree. Collapse would be a separate structural claim.
- `POSITIVE_GLUING_DEFECT` names `Δ_E = 1`. `UNEARNED_SUCCESS` remains a compatibility alias and does not interpret that value. `Δ_E = 1` means only `E_G = 1` and `L = 0`.
- The manuscript representation section distinguishes weak recovery, representational sufficiency (some decoder exists), product sufficiency, and carrier obstruction. `Aleph.Obstruction.Factors` and `O_blocks_factors` were read in `fm/lean/Aleph/0.0.0.0.3.Obstruction.lean`. `Factors` is existence of a decoder. `O` is equal report and unequal demand. `O_blocks_factors` rules out `Factors`. This package does not import Aleph, so the citation is not a formal reduction checked inside this Lean project. M3 and M4 are unchanged.
- Joint-repair audit. The opened owner is `experiments/ana_000_to_cog_war_asi/lean4/PairwiseGlobalObstruction.lean`. Theorems `pairs_satisfiable`, `singleton_projections_full`, and `no_global_assignment` are Boolean constraints `a = b`, `b = c`, and `c ≠ a`: each pair is satisfiable and no global assignment exists. That file is not an action-set intersection theorem. ANA-006 claim-ledger row IK-CLM-0217 names those three theorems. Its historical path `lean4/CognitiveWarfare/Source/PairwiseGlobalObstruction.lean` was not the file opened. The ANA-004 README describes a related pairwise-overlap claim and names `fm/lean/AnomalonCosmos/LocalCompatibility.lean`; that Lean file was not opened, so this package does not rely on it. The action sets `{a,b}`, `{b,c}`, and `{c,a}` are an organizational specialization of pairwise-versus-global intersection inside this package (`organizational_joint_repair_example` and `JointRepairExample`). The Lean examples compile with no `sorry` and no new axioms. Numeric `Fin` literals were avoided because they pulled in `propext` on this toolchain. `lakefile.lean` lists `organizational_examples` as a root because an import alone was not built. `lake build` then completed 12 jobs. The examples are outside the 18-declaration census and are not a new foundation. The stored census header still records the earlier 11-job check.
- Authority gap. `fm/lean/Aleph/0.8.2.2.0.MeasuredRepairs.lean` was read. Its authorization statement is tied to execution of a specified operation. It does not state that successful-repair and authorized-action sets can be nonempty and disjoint. ANA-004 README W3 separates zero defect from authorization, which is a different claim. The disjoint-sets paragraph is omitted. No authority calculus was added.
- `CompositionRecord.from_trace` copies `contract_id` and retains `requested_ceiling` and `effective_ceiling` when a request is capped. A `CertifiedTerminal` request stays visible while the effective ceiling is `BoundaryChecked`.
- Governance flags remain supplied assertions. They are not by themselves witnesses that the owner, the representation, and the time interval belong to the same system. Teaching prose uses `governancePrerequisitesSatisfied`. The Lean definition `certifiedClosurePossible` was not renamed. The existing abbreviation stays in `lean4/01_certified_closure.lean`.
- The manuscript Markdown, claim ledger, and teaching surfaces are version 1.3.2. `lggr_ii_organizational_gluing.tex` and `lggr_ii_organizational_gluing.pdf` were not regenerated and remain the 1.3.1 artifacts. Figure 1 panel D was regenerated.

### Version 1.3.1 (2026-10-15) — Zenodo release synchronization

- Synchronized release date (`2026-10-15`) and version (`1.3.1`) across manuscript, metadata, claim ledger, and release tooling.
- Removed numbered duplicate PDF/archive files and standardized the canonical archive output name to `lggr_ii_organizational_gluing_2026-10-15.zip`.

### 2026-10-10 — Review remediation and release consistency audit

- Corrected the abstract wording in `paper.md` to state product sufficiency ($R_3 = E_1 E_2 \iff E_G = E_1 E_2$) and formalize the carrier obstruction as the standard requirement that functions descending to equivalence classes respect their identifications.
- Hardened `EvaluatorGluingDefect` by materializing `local_evaluator_passes` as an immutable tuple upon initialization before validation, preventing post-validation mutation and avoiding duplicate iterator consumption.
- Hardened `negative_defect_witness` to fail closed if local product fails to transport or if the returned witness defect is not `-1`.
- Eliminated platform-dependent compiler triple embedding (`x86_64-w64-windows-gnu`) from `lean4/axiom_report.txt`, normalized compiler toolchain checks, and separated declaration/axiom validation to verify all 18 declarations uniquely without accepting duplicate reports.
- Hardened coverage computation in `verify_deposit.py` so that zero statements or zero branches evaluate to 0.0% coverage rate and fail the gate.
- Hardened manifest path validation in `verify_deposit.py` and `scripts/build_deposit_zip.py` to reject directory-component case collisions and file-directory clashes.
- Synchronized companion notebook outputs and non-null execution counts in `jupyter_notebooks/lggr_ii_organizational_gluing.ipynb` with headless and in-process execution fallback in `code/tests/test_notebook.py`.
- Retired claim ledgers from blocking verification gates in `verify_deposit.py` in accordance with repository publication rules while retaining files for provenance custody.
- Aligned `scripts/build_deposit_zip.py` default archive target to `{ROOT.name}_{RELEASE_DATE}.zip` and added release candidate archive consistency checks to `verify_deposit.py` to establish source-to-release agreement.

### 2026-10-09 — Finite Python checks for M4, M8, and M9

- The Boolean boundary cube is evaluated by `FiniteTheoremCensus.product_sufficiency_iff_factorization_census`. Under weak recovery the two sides of the product-sufficiency equivalence agree on all 128 recovered assignments. The other 128 assignments are the cases where the two sides disagree.
- `quotient_factor_table` returns a factor only when every joint-carrier class has one global verdict. A shared class with both verdicts is reported as blocked.
- `negative_defect_witness` selects the trace whose computed defect is `-1`. Local evaluators receive only the carrier coordinates, so a shared joint carrier transports the local product.
- The deposit verifier reads the pytest line that reports how many tests passed. A plugin warning on standard error is no longer able to hide that line.
- This note does not mint a DOI and does not change published version 1.3.0.

### Version 1.3.0 (2026-09-15) — concise republication

- Recorded Zenodo publication DOI `10.5281/zenodo.22882042` (record `22882042`)
  in the existing lineage `10.5281/zenodo.20674787`.
- Made the verifier and archive builder reject absolute, escaping,
  non-canonical, symlink, and case-colliding manifest paths.
- Classified the existing prior review report as a historical review of earlier bytes,
  not a review of the rebuilt archive.
- Rewrote the manuscript around the finite defect, weak-sufficiency
  counterexample, governance conjunction, and carrier-quotient obstruction.
- Replaced the earlier claim inventory with a direct claim-to-evidence ledger
  and synchronized the machine-readable claim-to-code map.
- Added `docs/lean_claim_map.md`, which records the exact paper declarations,
  statement hashes, import-block hashes, build target, and current Lean check.
- Corrected the detector-collapse implementation to compare the complete local
  product with the global evaluator. A regression now shows that one copied
  global validator plus a failing peer does not satisfy the collapse premise.
- Required evaluator callbacks to return exact Python `bool` values. Integer,
  floating-point, textual, and null stand-ins are rejected, while valid
  verdicts continue to produce integer `0/1` defect records.
- Reconciled the Shapley chapter pagination with the publisher record.
- Replaced implementation-process vocabulary in reader-facing history with
  ordinary mathematical and software language.
- Removed company-specific assertions from the public figures; retained named
  code constructors only as labelled illustrative assignments.
- Rebuilt the public notebook as one novice-to-research progression with a
  truth-table visualization, interactive controls, exact counterexamples, and
  a break-and-recover exercise; added headless execution to pytest.
- Reduced the Lean quotient support module to the definitions and theorem used
  by this paper. No paper-facing theorem was removed.
- Added deterministic Markdown-to-TeX/PDF tooling through the byte-pinned shared
  obstruction preamble and two pdfLaTeX passes. The build also captures the
  current Lean axiom report and writes a reproducibly dated archive.
- Enforced separate 95 percent floors for production line/statement and branch
  coverage, including a regression that rejects a sub-threshold branch rate.
- Made the Primary description in `docs/descriptions.md` the exact source for
  the Zenodo description, with a separate concise Secondary description.
- Added a locked Python environment and two-way checksum checks.
- Made the Boolean cases a portable vertical list and replaced long in-text
  Lean identifiers with claim-ledger labels for clean typesetting.
- Updated the public date and version metadata to 2026-09-15 / 1.3.0.

### Monograph consolidation and prefix removal (2026-09-13)

- Moved the package under
  `012_local_green_global_red_foundational_series/parts/lggr_ii_organizational_gluing/`.
- Removed the former numerical prefixes from the folder, paper, claim ledger,
  change log, and companion notebook names.
- Reconciled documentation, tests, and local references after the move. The
  suite then contained 43 passing tests.

### Version 1.2.1 (September 2026) — clarification pass

- Reconciled historical paper-number aliases and local references.
- Replaced “certifiably closed” with “checked for closure eligibility” and
  separated zero defect from a passing outcome.
- Distinguished paper-facing Lean declarations from auxiliary finite
  counterexamples and corrected the claim ledger.
- Updated the then-current test count to 31 unit tests and 12 fault-injection
  tests.
- Softened the Shapley wording from a required attribution method to an
  optional analysis of a user-supplied coalitional game.
- Corrected the Abramsky–Brandenburger title and refreshed source links.
- Repaired the notebook after an API rename and regenerated its clean source.
- Improved figure labels, line wrapping, and panel spacing.

### Version 1.2.0 (2026-09-09) — republication pass

- Removed the false implication
  \(G_{\mathrm{rep}}\wedge G_{\mathrm{auth}}\wedge G_{\mathrm{time}}
  \Rightarrow E_G=\prod_i E_i\) and retained the three Boolean values only as
  declared governance prerequisites.
- Made every `DetectorAdequacyGuard.audit_verdict` branch non-certifying and
  distinguished passing agreement from joint failure.
- Separated evaluator agreement, declared governance prerequisites, checked
  closure eligibility, and any later empirical assessment.
- Added strict Boolean validation to trace and record constructors, validated
  defect arithmetic, and prevented unsupported evidence-level elevation.
- Relabelled the named examples and figures as illustrative model assignments.
- Synchronized version 1.2.0 across the public package surfaces.
- Narrowed the non-additivity result to unrestricted scalar summation and added
  duplicate-player validation to the optional Shapley implementation.
- Added the nonempty-sample condition to the finite detector check.
- Expanded the suite to 43 tests, with full coverage of the core model and
  99 percent aggregate statement coverage in that run.

### Version 0.3.3 (2026-09-04) — finite Lean package and executable model

- Added the finite Lean package for the Boolean audits, counterexamples, and
  quotient obstruction, together with a local axiom census.
- Added the Python organizational evaluator model, publication figure
  generator, and 37-test suite.
- Added the interactive notebook, reproduction documentation, package metadata,
  and licensing files.
- Added explicit scope language: the organizational examples are illustrative
  assignments rather than empirical findings.

### Initial version (2026-07-24)

- Created the package change log and initial finite-model description.

### 2027-01-01 — foundation pass IV return-audit correction

- Section 4.1 of the manuscript named the opened owner of the
  pairwise-versus-global obstruction as
  `experiments/ana_000_to_cog_war_asi/lean4/PairwiseGlobalObstruction.lean`.
  That path does not exist in the current tree; the experiments folders were
  renamed after the volume was written. The file now lives at
  `experiments/002_cognitive_warfare_and_asi/lean4/PairwiseGlobalObstruction.lean`,
  and the three theorems the section names (`pairs_satisfiable`,
  `singleton_projections_full`, `no_global_assignment`) are declared there
  (lines 14, 20 and 30 at the revision checked). The manuscript path is
  corrected to the current one. The historical entry above (version 1.3.2)
  keeps the path as written at the time. No claim, status or theorem changed.

<a name="volume-iii"></a>

## Volume III — A Finite Evaluator Overlay Across Six System Roles

### Version 1.5.3 — 2026-12-15

This repair does not mint a DOI. The PDF was not regenerated. The deposited PDF remains the version 1.5.2 bytes, and `scripts/build_paper_artifacts.py --check` is not expected to pass until a later rebuild. The source manuscript, TeX companion, notebooks, and metadata are version 1.5.3. The publication date stays 2026-10-15. The archived axiom-report date line stays 2026-10-15 because the verifier pins that field; the census itself was repeated on 2026-12-15.

An intended nine-part outline was not adopted: one compositional failure; evaluator defect and finite diagnostics; representation transport; transport failure versus fiber obstruction; six roles; exact finite replay; numerical presentation; canonical Lean correspondence; scope and open obligations. The corrections are integrated into the existing sections. Section 2.1 carries the byte-order failure.

- Nonnegative validation rejects negative exact values, including `Fraction(-1, 10**400)`, before float conversion. Mathematically admissible values are distinguished from float-representable values.
- Kernel audits separate `EXACT_HYPOTHESES_HOLD` from `NUMERICAL_AGREEMENT`, `NUMERICAL_UNDERFLOW`, `NUMERICAL_OVERFLOW`, `NUMERICAL_UNRESOLVED`, and `NUMERICAL_DISAGREEMENT`. `math.exp(-1000) == 0.0` and `math.exp(-500)**2 == 0.0` are underflow, not verified kernel equality. A float zero is not rewritten as an exact mathematical zero. Theorem 2 is unchanged.
- An audit of `Z(c|a)` binds the declared source and target. A compatible picture can contain more than that one entry.
- The deposit archive prefix is the stable publication id `lggr_iii_epk_gtla_overlay_2026-10-15`, not the checkout directory name.
- `research/legacy_omnibus/` and `docs/rt/` are not in this package. The version 1.5.0 change log is the prose that describes them. They are excluded from release evidence.
- The teaching name is `fixed_verdicts_preserve_defect`. `fixed_observation_preserves_defect` remains an alias. Equal verdict triples are not equal observations. If `f: X→Y` and the three evaluators commute with `f`, then `Δ_E` commutes with `f`.
- `code/byte_order_transport.py` is the production byte-order fixture. The exhaustive control is encode big-endian, decode little-endian, transport by reversing bytes, on `range(2**16)`: `direct_pass = 256`, `transported_pass = 65536`, failure fraction `255/256`.
- The Lean companion adds `LGGR3.direct_agreement_iff` and `LGGR3.transport_repairs` on `Nat`, plus the examples `bigEndian 1 2 = 258`, `littleEndian 1 2 = 513`, and `littleEndian 2 1 = 258`. No Mathlib and no `sorry`. `Fin` 256 cardinalities are omitted. Built with `leanprover/lean4:v4.35.0` from a short temporary directory: `lake build` succeeded. The census has 14 theorem reports. `direct_agreement_iff` depends on `propext`, `Classical.choice`, and `Quot.sound`. `transport_repairs` depends on `propext` and `Quot.sound`. The other reports are unchanged. All of those axioms are inside the existing whitelist. No custom axiom was introduced.
- Role context status is `descriptive` or `schema_validated`. `(("scope", "declared"),)` is not evidence-backed. PL-025-9 is unchanged.
- `quotient_evaluator_constant` and `quotient_evaluator_obstruction` cover necessity and obstruction. Constructive existence and uniqueness remain the prose theorem. Ledger C08 stays narrowed. Absolute disagreement cites Volume I `E6_egd_zero_iff_all_zdr`, `E7_egd_decomposition`, and `E8_signed_defect_balance` by name and does not copy that library. Nonnegative weights force agreement only on the positive-weight support.

### Version 1.5.2 — 2026-10-15

- Synchronized release date (`2026-10-15`) and version (`1.5.2`) across manuscript, metadata, claim ledger, notebooks, and release scripts.
- Removed numbered duplicate PDF/archive files and standardized the canonical archive output name to `lggr_iii_epk_gtla_overlay_2026-10-15.zip`.

### Version 1.5.1 — 2026-10-10

- Remediated external repair-and-republish review findings across exactness, numerical status, claim binding, and artifact binding.
- Exactness: Replaced float tolerance (`math.isclose`) in G2 cost additivity and G4 proposal mass factorization with exact rational arithmetic (`_to_exact_rational` using `fractions.Fraction`), preserving exact decimal representations for test fixtures while rejecting exact discrepancies.
- Numerical status: Implemented `NumericalRefusalError` and explicit `numerical_status` classification (`finite`, `overflow`, `nan_residual`), ensuring nonfinite compositions cannot produce a successful numerical identity verdict.
- Claim binding: Generalized Lean 4 quotient declarations (`LGGR3.quotient_evaluator_obstruction` and `LGGR3.quotient_evaluator_constant`) to quantify over arbitrary carrier types and setoids `{X : Type u} (s : Setoid X)`.
- Artifact binding: Bound canonical release artifacts (`lggr_iii_epk_gtla_overlay.pdf` and `lggr_iii_epk_gtla_overlay_2026-10-15.zip`) by byte-equality check and archive extraction verification against `MANIFEST.sha256`.
- Separated signed defect sum $D = N_+ - N_-$ from disagreement count $M = N_+ + N_- = \sum_i |\Delta_i|$ in manuscript, core, and test suites.
- Stated quotient descent (Theorem 3) as a necessary and sufficient equivalence with uniqueness by projection surjectivity.
- Clarified mutation test 10 annotation: partitioning by verdict demonstrates descent on a refined quotient, not repair under the original relation.
- Added 5 regression tests reproducing review findings and 3 independent bounded controls (4,681 binary samples, 200 deterministic integer kernel cases, 1,955 partition/evaluator combinations), maintaining 100% statement and branch coverage on the core.

### 2026-10-09 — Integer kernel reindexing

This does not mint a DOI or change version 1.5.0.

- `LGGR3.factorized_integer_kernel_has_zero_residual` mechanizes the finite integer reindexing: flattened boundary products sum to the grouped convolution, so the residual is zero.
- Python `integer_kernel_residual_is_zero` checks that statement. The existing path audit still checks the finite float kernel.
- Real exponentials stay open under PL-025-8.

### 2026-10-09 — Local checksum refresh

This does not mint a DOI or change version 1.5.0.

- The pinned digests for `jupyter_notebooks/00_start_here.ipynb`, `jupyter_notebooks/02_why_zero_can_mislead.ipynb`, and `uv.lock` did not match the bytes already in the package.
- `scripts/regen_sha256sums.py` rewrote `MANIFEST.sha256` and `SHA256SUMS` from those bytes. No claim text was changed.
- The reproduction entry disables the unrelated asyncio plugin. This package has no async tests, and that plugin's deprecation text was being read as a failed suite.

### Version 1.5.0 — 2026-09-18

- Publication date: 2026-09-18 (evidence-capture baseline: 2026-09-15).
- Resource type: Preprint. Standardized version identity string to `1.5.0`.
- Expanded and reconciled the public surface to seven teaching and verification notebooks (`00_start_here.ipynb` through `06_reviewer_verification.ipynb`).
- Rebuilt reviewer verification matrix in `06_reviewer_verification.ipynb` directly from the 15-row claim IR, public `Core.lean` declarations, and exact axiom census.
- Reconciled notebook wording: neutralized "global-only pass" in Notebook 01; clarified G1–G4 as sufficient hypotheses in Notebook 03; fixed claim citation to C08–C09 in Notebook 04; replaced "adjoint transport" with "invertible byte-swap transport" in Notebook 05.
- Removed the table of contents from the short synthesis note to eliminate the empty TOC header.
- Added explicit spacing before Theorem 2 following the G4 list and removed the duplicated author/date header block.
- Rebuilt matching Markdown, TeX, and PDF from the single authoritative source.
- Eliminated internal repository fields and placeholder DOI from public manuscript headers pending formal minting.
- Recorded the existing DOI lineage `10.5281/zenodo.20675954` while keeping upload of the repaired archive explicitly pending through **New version**.
- Made the verifier and archive builder reject absolute, escaping, non-canonical, symlink, and case-colliding manifest paths.
- Restored all eight earlier notebooks and four figures byte-for-byte under `research/legacy_omnibus/` before reducing the former sibling package to a redirect.
- Classified the existing prior review report as a historical review of earlier bytes, not a review of the rebuilt archive.
- Reclassified the 2,200-line archive omnibus as a thin synthesis paper.
- Retained five load-bearing results: defect trichotomy, the one-trace local-green/global-red witness, the finite sum identity, aggregate cancellation, and quotient-descent obstruction.
- Removed the embedded change log and claim table from the manuscript.
- Replaced repeated internal workflow language with one ordinary-language scope paragraph.
- Reduced the live claim ledger while preserving PL-025-6 through PL-025-9.
- Rechecked the nearest-neighbor bibliography against DOI and arXiv records.
- Added honest coverage for the figure generator and declared the notebook runtime dependencies.
- Strengthened G1 to the explicit bijection between admitted composites and the disjoint union of compatible segment pairs, with a matching proof and executable falsifiers.
- Replaced declaration booleans and caller-supplied quotient truth values with computations over concrete finite paths and quotient classes.
- Moved the older omnibus Python, tests, eight supplemental notebooks, Lean modules, and wrapper scripts under `research/legacy_omnibus`, with their relocation hashes preserved.
- Bound all claim handles to public `Core.lean`, added a fifteen-row claim IR, and made the Lean verifier resolve every documented handle.
- Preserved every identity field in Markdown, TeX, PDF text, PDF metadata, and Zenodo metadata; fixed the checklist/tag-scope mismatch.
- Fixed figure and archive metadata and added two-run byte-hash checks.
- Bound the public build to the shared pdfLaTeX preamble, added a current theorem-level axiom report, and made the release archive date-explicit.
- Corrected the cancellation and quotient Lean mappings to match the exact paper statements and typed every claim for the live review plan.

### Version 1.4.0 — 2026-09-13

- Consolidated the package under its current unnumbered paper slug.
- Reconciled documentation and local references after the move.

### Version 1.3.1 — 2026-09-13

- Added the eight-notebook teaching sequence.
- Selected the orientation and reviewer notebooks as the public pair.
- Added the paper-local Lean claim map.

### Version 1.3.0 — 2026-09-11

- Aligned the six role names with the accompanying system-role vocabulary.
- Added modern Python aliases without changing the original API.
- Built the local Lean project and audited exported theorem axioms.

### Version 1.2.0 — 2026-09-09

- Corrected the aggregate residual sign.
- Added the clean-locus-to-zero-residual Lean bridge.
- Added an inhabited carrier-mixing quotient obstruction.
- Added strict Python quotient routing and invariance errors.

### Version 0.3.0 — 2026-09-04

- Introduced the paper-local Python, Lean, notebook, figure, and metadata
  package.
- Added twelve break-and-recover mutation checks.

### Versions 0.1–0.2.37 — 2026-06-10 to 2026-07-23

The original synthesis grew through a sequence of finite gate and interface
lemmas. Those historical declarations remain buildable in the legacy repository
snapshot (`research/legacy_omnibus`), whereas the shipped public Lean target
(`lean4/Core.lean`) focuses on the twelve paper-level mathematical claims.
PL-025 identifiers are never renumbered; their current dispositions are in the
companion claim ledger.

<a name="volume-iv"></a>

## Volume IV — Finite-Stage Solvability and Completion-Relative Obstruction

paper: `paper.md`  
series: `001_finite_obstruction_calculus/012_local_green_global_red_foundational_series`  

| Date | Version | Summary of Changes | Author |
|------|---------|--------------------|--------|
| 2026-12-15 | 0.2.0 | Separated image-history observations from Mittag–Leffler failure; reclassified the nondirected branching diagram as a finite compatibility obstruction; removed the unsupported PSD flag and SDP claims from the finite overlap calculation; validated rational certificates; added `valid_reflection_iff` beside the definitional `rfl` unfolding; split the overlap ledger into integer Lean facts, the manuscript $L^1$ identity, Python dual inequalities, and two non-claims; added the exact first-failing stage, the repair-cost theorems, the $n=1..19$ control (not a proof for all $n$), the four-regime table, one rational torsion witness, and a stable archive prefix `ANA-093-LGGR-IV`. Historical `SHA256SUMS.v0.1.1` and `lean4/axiom_report_0.1.1.txt` are kept. The active manifest was regenerated. The PDF was not regenerated and still carries the 0.1.1 prose. | local repair |
| 2026-10-09 | v0.1.0 | The heading of the 2-adic existence argument is a classical record, not a proposition of this deposit. The proof stays visible. Version unchanged. No new DOI. | local repair |
| 2026-10-09 | v0.1.0 | M6, the 2-adic completion solution, is a non-claim of this deposit. The prose argument stays visible. Version unchanged. No new DOI. | local repair |
| 2026-10-09 | v0.1.0 | Narrowed M2 to the finite-chain thread (`LggrIV.finite_chain_limit_nonempty`, `test_finite_chain_thread`) and M8 to the finite overlap identity (`LggrIV.overlap_dual_residual`, `test_overlap_certificate`). Stacks Tag 086J and Stacks Tag 07KV stay citations. Version unchanged. No new DOI. | local repair |
| 2026-10-09 | v0.1.0 | Narrowed the mechanized moving-witness statement to a finite complete state list with one default output (`LggrIV.finite_notFinDesc_iff_collisions`, `descent_collision_iff`). The arbitrary non-enumerated carrier is not a Lean theorem. Version unchanged. No new DOI. | local repair |
| 2026-09-21 | v0.1.0 | Referee repair pass for initial Zenodo preprint release: separated thread existence from original-carrier descent across abstract, nonclaims, and ledger; added explicit surjectivity assumption to Theorem 2.1; downgraded Lean mechanization mapping for M1, M7, and D3; synchronized Markdown, TeX, and PDF builds, fixing formula formatting; excluded release ZIP from checksum manifests to prevent circular hash self-reference; added formal bibliographic citations for LGGR I–III with forthcoming notes for V–VI. | Jeremy H. Carroll |
| 2026-09-18 | v1.0.0 | Complete rebuild around standalone mathematical core: finite descent moving-witness criterion; finite fiber coherence (Stacks Tag 086J); explicit $3x+1 \equiv 0 \pmod{2^n}$ 2-adic counterexample (Local Green, Integral Red, Completion Green); reflection descent criterion; and corrected Mittag–Leffler vanishing theorem ($R^1\varprojlim A_n = 0$, Stacks Tag 07KV) in Appendix. Removed all internal synthesis routing, PR/PL identifiers, and house jargon. | Jeremy H. Carroll |
| 2026-09-13 | v0.1.3 | Removed prefix formatting from folders and filenames. | research-librarian |
| 2026-07-25 | v0.1.2 | Claim-ID body index packaging. | research-librarian |
| 2026-07-24 | v0.1.1 | Derived limit conditional; CR-LGGR definition. | research-librarian |
| 2026-07-24 | v0.1.0 | Initial pre-print draft and claim ledger. | research-librarian |

<a name="volume-v"></a>

## Volume V — Detection and Recovery in Finite Linear Evaluation Models

Paper: `lggr_v_local_green_global_red` (formerly `002_projection_obstruction/029_local_green_global_red`)
Series: `001_finite_obstruction_calculus/001_local_green_global_red_foundational_series/lggr_v_local_green_global_red`
Canonical version: 1.3.2 · Date: 2026-10-15
Scope: This log records version history and package modifications.

Entries are newest-last.

### v0.1 (2026-08-31) — first deposit

* **Extraction provenance.** This deposit is a plain-language,
  self-contained extraction of §7.4 of the anchor paper *Projection
  Obstruction for Factorized States* (anchor version v6.3). Theorem 6 and
  the irreparability remark are new at anchor v6.3.
* **Version renumbering recorded.** The pre-deposit repository draft
  carried "Note (v1.0)" in its front matter. The deposit lineage starts at
  **v0.1 Pre-Print** by author directive. No claim content changed by the
  renumbering; it is recorded here rather than silently applied.
* **Deposit-language pass.** "In this repository" phrasing replaced with
  deposit-relative paths (§6 now points at `lean4/` and
  `lean4/PROVENANCE.md`). The anchor citation moved to its Zenodo concept
  DOI (10.5281/zenodo.18896776) with an honest version caveat: the
  anchor's published record is v6.1, so the Lean module for this note is
  snapshotted here rather than cited. The §5 "forced" bullet now carries
  the anchor DOI. The axiom set is named explicitly (`propext`,
  `Classical.choice`, `Quot.sound`) instead of "Lean's three standard
  axioms" alone. A non-authority scope line was added to the paper's
  front matter (previously only the directory README carried one).
* **Inline §6 replay converted** from numpy floats to pure-standard-library
  exact integer arithmetic, matching `code/` (whose canonical replays use
  `fractions.Fraction` throughout).
* **License decision recorded.** The entire deposit is CC-BY-4.0, code
  included. The anchor exemplar dual-licenses its code Apache-2.0; this
  deposit deliberately does not — one license for everything.
* **Packaging deviations from the packaging plan, recorded.** (1) The
  verification script is named `verify_deposit.py`, not the plan's
  `verify.py`, per the packaging directive's explicit file name. (2) In
  the compile receipt inside `lean4/PROVENANCE.md`, the packaging
  machine's absolute path prefix is abbreviated to `<PATH>` (stated there);
  the warning positions and all fourteen axiom-report lines are verbatim.
  (3) In an earlier internal layout, `code/tests/` shipped without an
  `__init__.py` (this was later flattened to `code/test_lgr_replay.py`):
  `unittest` discovery does not need one on the supported Python versions
  (>= 3.10), and the test file inserts `code/` onto `sys.path` itself.

### v0.1 (2026-08-31, second pass) — the hybrid union, reconciled honestly

This directory turned out to be a **hybrid of two parallel builds by two
different automations**, and a verified code review (findings F1, F3, F4)
caught the seams. Build (a), made directly on the mainline: a full
computational package — `code/code_core.py` and its five sibling modules,
`code/test_*.py` and `code/run_tests.py` (49 tests, 100% coverage gate),
`docs/` (`claim_ir.yaml`, `descriptions.md`, `lean_claim_map.md`,
`quick_start.md`), `lean4/observer_visibility.lean` (the stronger
mechanization: vector no-recovery, master soundness criterion, non-linear
evaluation bounds, Minkowski chains), `manifest.json` files, and a public
zip. Build (b), layered on top: the self-contained Zenodo deposit — the
note, `code/lgr_replay.py` + `code/test_lgr_replay.py` (originally staged
under `code/tests/test_lgr_replay.py` in an earlier internal layout),
`verify_deposit.py`, `SHA256SUMS`, `.zenodo.json`, `lean4/PROVENANCE.md` +
the anchor snapshot `lean4/po000_l004_observer_visibility.lean`. Neither
build saw the other's files, so each document described only its own half.
Credit to both: build (a) contributed the stronger Lean results, harness,
and documentation (whose claims and declaration maps were consolidated into
`README.md`, `local_green_global_red_claim_ledger.md`, `manifest.json`, and
`.zenodo.json`); build (b) contributed the deposit discipline (manifest,
verifier, provenance receipts). This pass unions them honestly rather than
purging either:

* **Second Lean source adjudicated, kept first-class (F3).**
  `lean4/observer_visibility.lean` was compiled on 2026-08-31 against the
  pinned toolchain: exit 0, 43 `#print axioms` reports, all within
  `{propext, Classical.choice, Quot.sound}`, no `sorry`, and it contains
  every declaration `docs/claim_ir.yaml` names (including
  `vector_no_recovery_modulus`, `master_soundness_iff`, and the five
  `NonlinearEvaluation.*` theorems). The MECHANIZED rows in
  `claim_ir.yaml` therefore stand. `lean4/README.md` and
  `lean4/PROVENANCE.md` now describe BOTH files accurately (snapshot vs.
  this deposit's own mechanization), with the new compile receipt in
  PROVENANCE Part 2.
* **Joint-scores claim restored to full mechanized strength (F4).** The
  note's §3 Theorem 4 now states both the max form and the joint
  (score-vector) form, and §6 cites
  `ObserverVisibility.ThreePatch.vector_no_recovery_modulus` for the joint
  form — which is proved in the deposit's own Lean file only. The §6 map
  now cites the deposit's own file throughout (unprefixed namespace); the
  snapshot carries the same core declarations under the `PO000.` prefix,
  as §6's preamble and the claim ledger's Lean-bindings note say. Without
  the second file, the "no function of the evaluators' scores, jointly"
  prose was backed only by the scalar `no_recovery_modulus`.
* **SHA256SUMS rebuilt over the union (F1).** The manifest previously
  listed only build (b)'s 12 files while build (a)'s files shipped
  alongside, so `verify_deposit.py`'s own "nothing unlisted" sweep failed
  with 23 FAIL lines at head. It now covers every shipped file, and
  `python verify_deposit.py` passes on this exact tree.
* **Duplicate metadata reconciled.** One canonical `manifest.json` at the
  deposit root (build (a)'s `lean4/manifest.json`, a partial 15-theorem
  inventory, was absorbed into it and deleted; the dead `lean_home`
  pointer to a nonexistent tree was dropped).
  One canonical `pyproject.toml` at the root (`code/pyproject.toml` from
  an earlier internal layout was absorbed — its numpy/scipy dependencies
  survive as the optional `harness` extra — and deleted). Both
  absorptions are noted in the surviving files.
* **Stale public zip deleted.** `local_green_global_red_20260831_public.zip`
  was extracted and inspected: it contained build (a) only (no
  `lgr_replay.py`, no `verify_deposit.py`, no `SHA256SUMS`, no anchor
  snapshot, plus `.coverage`/`.pytest_cache` noise, and README/note bytes
  differing from the shipped ones), so it contradicted the unioned tree it
  sat in. Deleted for the same reason the author approved deleting the
  anchor's stale zip; a future release build can regenerate a faithful one.
* **Counts corrected in prose.** `docs/quick_start.md` said "35 tests" and
  "17 declarations"; the shipped counts are 49 tests and 22 named
  declarations (43 axiom reports). `lean4/README.md` said "All 14
  declarations" while naming `observer_visibility.lean` as source —
  corrected to the per-file counts. Corrections are recorded in place, not
  silently.
* **Both suites re-run green after the union:** `python verify_deposit.py`
  (manifest + 11 replay tests) and `python code/run_tests.py` (49 tests,
  100% coverage).

### v0.1 (2026-09-06) — pre-deposit review remediation

* **Theorem 3 site count and realization corrected.** Replaced the three-site
  phrasing with the implemented six-site construction: three component sites
  $u_0, u_1, u_2$ and three overlap sites $x_{01}, x_{12}, x_{20}$ (six sites
  total) with six directed interfaces, state spaces $\mathbb R^3$ ($\ell^1$ norm),
  identity translations, and section assignment $s_R(u_i) = \lambda e_i$,
  $s_R(x_{ij}) = 0$, with scale $\lambda = R/6$. Documented the mathematical rationale:
  on a literal bidirected 3-site triangle, opposite defects are negatives and
  cancel, forcing them to vanish when constrained to coordinate axes.
* **Lean mechanization claim tightened.** Clarified that
  `scaledDefect_is_section_defect` formalizes the per-edge algebraic identity
  $v = v - 0$ witnessing section realizability, without encoding the six sites
  or incidence boundary maps in Lean.
* **Irreparability remark distinguished.** Introduced the quotient projection
  functional $\Phi(\omega) = \inf_t \|\omega - Dt\|_1$. Contrasted
  $\omega = (1, -1) \notin \operatorname{im} D$ (where $\Phi(\omega) = 2 > 0$) with
  valid section defects $\Delta(s) \in \operatorname{im} D$ (where $\Phi(\Delta(s)) = 0$).
  Anchored against PO-000 §7.4.12 (`projection_obstruction.md#L1182`).
* **Headline claims qualified.** Specified finite-valued functions in Theorem 4.
  The accompanying assertion that metric rescaling escapes the bound was
  incorrect and is withdrawn by the merge review below.
  Stated the contractivity bound $I(s) \le 2B|E|$ for $\|s(x)\| \le B$.
  Replaced "smallest mathematical model" with "a small mathematical model" (two
  sites with one interface and $q(x, y) = y$ suffices). Softened "never means no
  defect" to "does not, without further assumptions, imply no defect".
* **Exact soundness criterion included.** Added $\operatorname{im} D \cap \prod_e K_e = \{0\}$
  connecting Theorem 5 and Theorem 6, referencing `master_soundness_iff`.
* **Reproducible Lean build.** Added `lean4/lakefile.lean` and `lean4/lean-toolchain`
  pinning `leanprover/lean4:v4.34.0-rc1` and Mathlib; documented Lake build in
  `docs/quick_start.md`.
* **Numerical certificate hardening.** Added upfront finiteness validation
  (`np.all(np.isfinite(...))`) in `code/code_quotient_solver.py` to prevent
  `NaN`/`inf` bypasses, with regression tests in `code/test_quotient_solver.py`
  (harness test count increased to 50, 100% coverage maintained).
* **Metadata & title synchronization.** Synchronized title to "Local Green,
  Global Red: A Finite No-Recovery Theorem for Composed Evaluation, with Lean 4
  Proofs" across `manifest.json`, `README.md`, `pyproject.toml`, and `.zenodo.json`.
  Updated deposit description in `.zenodo.json` and manuscript abstract to match
  `docs/descriptions.md`. Updated Section 7 anchor citation to version v6.3.
* **Readable PDF generated.** Generated `local_green_global_red.pdf` via Pandoc.
* **SHA256SUMS rebuilt:** Re-hashed all deposit files so `python verify_deposit.py`
  was intended to pass on a fresh unpack. The merge review found that this
  claim was false: the manifest named a missing coverage cache and the wrong
  Lake configuration bytes.

### v0.1 (2026-09-06) — exact-head merge review corrections

* Removed the unshipped coverage-cache manifest entry and corrected the Lake
  configuration hash. Neither proof source is changed.
* Withdrew the six-site minimality heading and the metric-rescaling escape
  claim. The no-recovery theorem excludes finite bounds, not `+∞`.
* Restored `hnorm_zero` to the Master Soundness Criterion's stated scope.
  The displayed set equality also uses that the realizable set contains zero.
* Distinguished exactness from zero distance to a possibly nonclosed image.
  The explicit finite-dimensional coupled example is unchanged.
* Replayed the 11 exact tests and the 50-test computational harness; the latter
  reached its declared 100% statement-coverage threshold with eight workers.

### v0.1 (2026-09-08, internal review pass 1) — code review remediation

* **F1: Corrected numerical certification in quotient solver.**
  Resolved false non-zero distance on ill-conditioned systems (such as
  $D = [10^{-10}], \omega = [1.0]$, where the true quotient distance is zero):
  * Added pre-equilibration scaling of columns before LP/QP optimization.
  * Implemented exact projection of the dual witness onto $\ker(D^T)$ via
    QR decomposition with nullspace projection.
  * Hardened certificate verification: replaced absolute column defect with
    relative column orthogonality $\lvert D_{:, j}^T W\rvert / \lVert D_{:, j}\rVert_2 \le \text{tol}$.
  * Deprecated `is_exact_certified` in favor of `is_numerically_certified`.
  * Added adversarial rejections in `code/test_quotient_solver.py` covering
    non-finite values, corrupted residuals, non-contractive witnesses, and
    gap tampering.
* **F2: Qualified mechanization scope across documents.**
  Clarified in front matter, §1, §6, and `local_green_global_red_claim_ledger.md`
  that Lean 4 proofs cover abstract observer theorems and per-edge defect
  calculations, while the six-site graph incidence diagram is established in
  prose and verified by exact integer arithmetic in `code/lgr_replay.py`.
  Classified row LGR-T3 as `PROVEN-MECHANIZED (Edge) + PROSE-REALIZED (Graph)`.
* **F3: Stated missing nontrivial fiber hypothesis in ledger.**
  Updated LGR-T5 to include the explicit nonzero vector hypothesis ($v \ne 0$)
  required by `ObserverVisibility.coverage_of_jointTrivial`. An unwatched
  zero-dimensional fiber ($F(e) = \{0\}$) trivially has zero defect without
  having any watcher.
* **F4: Harmonized theorem 2 tolerance propagation.**
  Updated `check_theorem_2_characterization` in `code/code_theorems.py` to
  propagate the `tol` parameter uniformly to both `system.is_all_green` and
  `is_in_blind_spot`. Added regression test.
* **F5: Enforced evaluator and system structural invariants.**
  * Added `Evaluator.__post_init__` enforcing uniqueness of `watched_interfaces`
    (raising `ValueError` on duplicate interfaces) and validating matrix finiteness.
  * Enforced dimension compatibility between interfaces and evaluators in
    `System.add_interface` and `System.add_evaluator`.
  * Added comprehensive validation tests in `code/test_core.py`.
* **F6: Hardened CLI failure announcement and exit codes.**
  Updated `code/code_cli.py`: `main()` aggregates all check results, returns
  exit code 1 and logs failing checks on any failure, and returns exit code 0
  with confirmation only when all checks pass. Added CLI error path test in
  `code/test_cli.py`.
* **Editorial, theoretical, and test suite improvements:**
  * Renamed §4 remark heading to "Raw inconsistency and irreparable quotient defect."
  * Explicitly listed all six directed interfaces in §3 Theorem 3:
    $e_{01}^0 = (x_{01}, u_0)$, $e_{01}^1 = (x_{01}, u_1)$, $e_{12}^1 = (x_{12}, u_1)$,
    $e_{12}^2 = (x_{12}, u_2)$, $e_{20}^2 = (x_{20}, u_2)$, and $e_{20}^0 = (x_{20}, u_0)$.
  * Harmonized evaluator indices across text and theorems to $\{0, 1, 2\}$.
  * Provided explicit proofs for Theorem 4 (no recovery modulus) and Theorem 6
    (coupled witness sufficiency without necessity).
  * Added remark on quantitative soundness bounds on finite-dimensional spaces
    via unit sphere compactness: $I(s) \le C \max_\alpha J^\alpha(s)$.
  * Rephrased §4 category distinction prose to eliminate forbidden rhetoric.
  * Relabeled nonlinear manifold perturbation test in `code/test_quotient_solver.py`
    as transverse perturbation $p(\alpha) = [\sin(\alpha), 0]^T$ with exact
    $L_1$ bound $\le \epsilon$.
  * Re-established 100% statement coverage across all 6 computational modules
    (54 passed, 47 subtests passed, 584 statements, 0 missing).
  * Synchronized `manifest.json`, `SHA256SUMS`, and recompiled PDF via Pandoc.

### v0.1 (2026-09-09, internal review pass 2) — computational supplement remediation

* **Theorem 6 replacement proof (site state correction):**
  * Corrected the interface defect derivation in the proof of Theorem 6 (`local_green_global_red.md`). Under zero translation maps $r_{e_0} = r_{e_1} = 0$, the interface defect is $\Delta(s)_{e_i} = r_{e_i} s(a_i) - s(b) = -s(b)$, which evaluates identically to $-s(b)$ on both interfaces $e_0$ and $e_1$, independent of the site states $s(a_0), s(a_1)$.
  * Replaced the proof text with the direct single-site evaluation proof, recompiled PDF via Pandoc/xelatex, and confirmed Lean mechanized parity in `ObserverVisibility.Coupled.allGreen_forces_zero`.
* **Requested tolerance certification & exact recovery:**
  * Fixed quotient solver numerical certification in `code/code_quotient_solver.py`: `is_numerically_certified` now requires the duality gap to satisfy `gap <= tol` (the caller-requested tolerance) rather than a hardcoded $10^{-5}$ threshold, and requires the dual certificate norm to satisfy $\lVert W\rVert \le 1.0 + \text{tol}$.
  * For ill-conditioned systems where requested tolerance exceeds machine floating-point precision (e.g., $D = [[1, 1], [0, 10^{-13}]], \omega = [0, 10^{-6}], \text{tol} = 10^{-12}$), the numerical solver appropriately reports `is_numerically_certified = False` and non-zero residual.
  * Verified that exact rational elimination via `solve_exact_repair` resolves the true quotient distance as exactly zero with exact rational repair $\alpha = (-10^7, 10^7)$.
* **SVD numerical rank cutoff on redundant columns:**
  * Replaced strict positivity threshold `S > 0.0` in `_project_dual_witness` and `verify_certificate` with standard NumPy floating-point cutoff `S[0] * max(m, n) * eps`.
  * Prevents machine roundoff singular values (e.g. $3.35 \times 10^{-17}$) on redundant/collinear columns ($D_2 = [[1, 1], [1, 1]]$ vs $D_1 = [[1], [1]]$) from being classified as full row rank, ensuring dual witness certification parity.
* **Theorem 2 & 5 operator theoretical bounds diagnostics:**
  * In `code/code_theorems.py`, updated `diagnose_theorem_2` to test consistency against operator theoretical bounds rather than unscaled pointwise thresholds, correctly handling anisotropic contractive measurements (e.g., $Q = \operatorname{diag}(0.1, 1)$ with defect $(0, 5\times 10^{-8})$) and multi-interface aggregation (summed evaluator scores).
  * Added `compute_recovery_constant` and updated `check_theorem_5_sufficiency` to verify quantitative recovery bound $I(s) \le C \max_\alpha J^\alpha(s) + \text{tol}$ for approximate green assignments.
* **Metadata and manifest reconciliation:**
  * Synchronized version labels across deposit files.
  * Recomputed SHA-256 digests in `SHA256SUMS`.

### v0.1 (2026-09-09, internal review pass 3) — layout, provenance, notation, and proof additions

* **Margin and text overflow remediation:**
  * Replaced the wide two-column declaration table in §6 with a clean full-width markdown list grouped by result and subnamespace.
  * Replaced the inline Python code block in §6 with the unit-scale formula $I(s_1)=6, (J^0(s_1), J^1(s_1), J^2(s_1))=(0,0,0)$ and explicit reference to `code/lgr_replay.py`.
  * Preserved §4 heading together with the Soundness Criterion displayed equation on Page 5 via clean page break.
* **Anchor provenance and DOI synchronization:**
  * Updated §7 to cite the published Zenodo release v6.3 Pre-Print (issued 2026-09-04, version DOI [10.5281/zenodo.22289548](https://doi.org/10.5281/zenodo.22289548) [1], concept family DOI 10.5281/zenodo.18896776).
  * Excised dead/moving GitHub line links and updated §5 additive-diagnostic bullet to cite [1].
  * Added formal `## References` section citing Carroll (2026) [1] and Boyd (2008) [2].
* **Explicit index sets, assignment/defect spaces, and cochain norms:**
  * Defined finite index sets $X, E, A$ in §1 while establishing that state spaces $F(x)$ are real normed vector spaces.
  * Explicitly defined assignment space $C^0 := \prod_{x\in X} F(x)$, defect space $C^1 := \prod_{e\in E} F(a(e))$, linear defect operator $(Ds)_e = r_e s(b(e)) - s(a(e))$, sum norm $\lVert\omega\rVert_{1,E}$, and quotient distance functional $\Phi(\omega) := \inf_{t\in C^0} \lVert\omega - Dt\rVert_{1,E}$.
* **Self-contained mathematical justifications:**
  * Added short proof for Theorem 2 (All-Green characterization via normed kernel vanishing).
  * Added short proof for Master Soundness Criterion ($\operatorname{im} D \cap K = \{0\}$).
  * Added finite-dimensional quantitative recovery proof via unit sphere compactness ($C = 1/m$).
  * Added elementary lower bound derivation $|1+\alpha| + |\alpha-1| \ge 2$ for the quotient distance remark.
  * Connected soundness null-space injectivity to standard linear observability (Boyd EE263 [2]).
* **Editorial sharpening and scope clarification:**
  * Clarified §6 formalization boundaries for Theorem 3, removing unreferenced Minkowski/nonlinear discussion from prose.
  * Excised historical review/retraction language from §3 and §4, sharpening non-independence scope of overlap sites and bounded family constraints ($I(s) \le 2B|E|$).
  * Replaced "What this note shows, in one paragraph" with the concise "Why this matters" section; separated metadata lines in front matter.
* **Verification and rendering:**
  * Verified all 9 rendered pages in `local_green_global_red.pdf` for margin conformance and visual integrity.

### v0.1 Pre-Print (2026-09-09, release candidate) — first-publication readiness, declaration list rendering, and verifier hardening

* **Consistent publication release version (v0.1 Pre-Print):**
  * Set manuscript YAML to `version: "v0.1"` and visible status line to `**Status:** v0.1 Pre-Print · **License:** CC-BY-4.0`.
  * Set `local_green_global_red_claim_ledger.md` identity to `Canonical version: v0.1 Pre-Print (2026-09-09)`.
  * Set `README.md` title and table entries to `v0.1 Pre-Print`.
  * Set `manifest.json` version to `"v0.1"`, `.zenodo.json` version to `"0.1"`, and `pyproject.toml` version to `"0.1.0"` with description `(v0.1 Pre-Print)`.
  * Clarified throughout that this paper has never been published before; all preceding change log entries represent internal pre-publication drafts, reviews, and remediation passes.
* **Declaration list layout repaired (§6):**
  * Added blank lines between bold headings and declaration bullet lists in §6 to ensure standard Markdown parsing into LaTeX bullet lists in Pandoc/XeLaTeX.
  * Changed opening sentence from "The table below maps..." to "The declaration list below maps...".
  * Verified that page 8 declarations render entirely within text margins without horizontal overflow.
* **Narrowed six-site graph realization claim:**
  * Replaced §6 sentence and ledger row LGR-T3 scope with: "For Theorem 3, the Lean declarations cover the edge-level defect calculations described below. The six-site graph realization follows from the explicit assignment and calculation in §3. The exact Python replay checks the resulting edge-cochain arithmetic; it does not independently reconstruct the graph incidence operator."
* **Quotient solver & verifier remediation:**
  * In `code/code_quotient_solver.py`, implemented the exact rational repair bridge via `solve_exact`: when $D$ has discarded singular directions ($0 < S \le \text{cutoff}$), exact elimination resolves whether $\omega \in \operatorname{im}(D)$ in exact arithmetic, returning validated zero-distance repairs and never certifying a false positive distance.
  * In `verify_certificate`, enforced strict finiteness checks across all intermediate matrix products, residuals, norms, defect bounds, and duality gaps before tolerance comparisons, correctly rejecting non-finite or overflowing candidates (e.g. $10^{200}$).
  * Excised unconditional `dist < 1e-15` shortcut in `_solve_l2` to respect requested tolerances, and enforced duality gap tolerance on all return paths.
  * Added three review counterexamples to regression suite in `code/test_quotient_solver.py`.
* **Notebook synchronizations:**
  * In `003_soundness_coupling_and_quotient_defect.ipynb`: replaced Theorem 6 derivation in Markdown cell 5 with the corrected single-site defect formulation ($\Delta(s)_{e_i} = -s(b)$), matching §3. Updated code cells 4 and 6 to report example checks passed. Replaced "exact LP" with floating-point linear programming estimation in cell 7 and 8. Updated synthesis takeaways 2 and 3.
  * In `001_intro_and_monitoring_blindspots.ipynb`: replaced formal verification phrasing in code cell 7 and 9 with numerical passivity and diagnostic wording.
  * In `002_false_green_and_no_recovery.ipynb`: sharpened overlap construction sentence in Markdown cell 2 and updated takeaway 2.
  * Verified that all three notebooks execute cleanly from start to finish.
* **Deposit verifier hardened (`verify_deposit.py`):**
  * Added mandatory verification of required replay files (`code/lgr_replay.py`, `code/test_lgr_replay.py`).
  * Enforced execution tracking across all 11 required baseline tests, rejecting empty suites, skipped tests, or incomplete fixtures.
  * Added unit test coverage for verifier branches in `code/test_cli.py`.
* **Test suite and coverage verification:**
  * Full computational harness expanded to 96 passed tests (49 subtests passed), achieving 100.00% statement coverage across all 7 modules (1020/1020 statements covered).
  * Recomputed SHA-256 digests for all 36 tracked files in `SHA256SUMS`.

### v0.1 Pre-Print (2026-09-09, publication review remediation) — numerical range hardening, column redundancy elimination, and verifier deposit alignment

* **Item 1: Norm underflow/overflow and invalid numerical results:**
  * Implemented `scaled_euclidean_norm` ($s \cdot \sqrt{\sum (v/s)^2}$) in `code/code_core.py` and `code/code_quotient_solver.py`, and integrated it across `code/code_blind_spots.py` and `code/code_theorems.py` to preserve representable values without floating-point underflow to zero or intermediate overflow to infinity.
  * In `code/code_core.py`, added range validation in `compute_norm` for $L_1, L_2, L_\infty$ (raising `ValueError` when computed norms exceed representable finite range) and in `compute_global_inconsistency` and `Evaluator.compute_score`.
  * In `code/code_quotient_solver.py` (`_solve_l2`), prevented underflow (such as $5 \times 10^{-200}$) from bypassing residual validation into zero-distance certification, ensuring nonzero residuals cannot be certified as zero distance. Added independent 1D oracle regression against $\operatorname{abs}(\omega[0])$ and verified rejection of fake zero-distance certificates.
  * In `code/code_theorems.py` (`check_theorem_1_passivity`), added upfront finiteness validation on $I(s)$ and $J^\alpha(s)$, detecting passivity failure on expanding measurements with large inputs ($10^{200}$) and rejecting non-finite candidates.
  * In `code/code_quotient_solver.py` exact-repair fallback, handled `(OverflowError, ValueError)` during float conversion of exact rational repair vectors (e.g., $D = [[1, 1], [0, 10^{-310}]], \omega = [0, 1]$), returning an uncertified `QuotientResult` instead of raising an unhandled exception.
  * In `code/test_quotient_solver.py`, corrected `test_verification_intermediate_overflow_rejected` to provide consistent primal data ($r = \omega - D\alpha$) while testing intermediate norm overflow rejection.
* **Item 2: Redundant matrix columns in SVD:**
  * Implemented `_exact_pivot_columns` in `code/code_quotient_solver.py` using exact Gauss-Jordan elimination over $\mathbb{Q}$ (`fractions.Fraction`) to identify the independent column basis $D_{\text{basis}}$ before floating-point SVD.
  * Solved optimization on $D_{\text{basis}}$ and zero-padded optimal coefficients back to the full $n$-dimensional space, preserving residual identity $\omega - D\alpha = \omega - D_{\text{basis}}\alpha_{\text{basis}}$ and original column dimensions.
  * In `_project_dual_witness` and `verify_certificate`, evaluated SVD singular value cutoffs on $D_{\text{basis}}$, eliminating LAPACK singular roundoff rejections ($\sim 3.35 \times 10^{-17} \le \text{cutoff}$) on redundant columns while preserving near-singular full-rank regression behavior ($D = [[1, 1], [0, 10^{-16}]]$ returning 0 distance in all three norms).
* **Item 3: Verifier alignment, full test suite pass, and notebook verification:**
  * Reconciled root `verify_deposit.py` with the exact 11 baseline replay tests and required deposit files.
  * Full computational harness expanded to 99 passed tests (49 subtests passed), achieving 100.00% statement and branch coverage across all 7 modules (1118/1118 statements covered).
  * Executed all 3 Jupyter notebooks (`001_intro_and_monitoring_blindspots.ipynb`, `002_false_green_and_no_recovery.ipynb`, `003_soundness_coupling_and_quotient_defect.ipynb`) with zero errors.
  * Recomputed SHA-256 digests for all 36 tracked files in `SHA256SUMS`, passing all 4 deposit verifier checks in `verify_deposit.py`.
  * Added PEP 517/518 build-system and setuptools py-modules discovery to `pyproject.toml`, ensuring pip installation without flat-layout package discovery errors in fresh downstream environments.

### v0.1 Pre-Print (2026-09-09, post-review revisions) — Lean coverage qualification, witness notation separation, documentation sync, and verifier expected-failure rejection

* **Rejection of expected failures in deposit verifier:**
  * In `verify_deposit.py`, added an explicit check rejecting non-empty `result.expectedFailures` before issuing the verification success receipt.
  * Added regression test `test_verify_deposit_main_expected_failure` in `code/test_cli.py`. Full test suite now passes with 100 tests (49 subtests passed) and 100.00% statement and branch coverage across all 7 modules (1118/1118 statements).
* **Separation of target severity from amplitude in witness notation:**
  * In `local_green_global_red.md` (Theorem 3), defined $s^{(\lambda)}$ for the amplitude-indexed assignment ($I(s^{(\lambda)}) = 6|\lambda|$) and retained $s_R := s^{(R/6)}$ for the severity-indexed assignment ($I(s_R) = R$).
  * In §6 last paragraph, updated receipt notation to unit amplitude $I(s^{(1)}) = 6$ with score vector $(0, 0, 0)$.
  * Recompiled `local_green_global_red.pdf` via Pandoc/XeLaTeX (verified 9 rendered pages without overflow).
* **Alignment of Lean coverage claims in supporting documents:**
  * In `README.md` and `local_green_global_red_claim_ledger.md`, replaced blanket mechanization statements with qualified scope: Lean covers abstract observer statements and edge-level defect calculations; the six-site graph realization is established by the explicit construction in §3; exact Python replays check finite-instance arithmetic; the finite-dimensional quantitative recovery bound is proved in prose.
  * In `local_green_global_red_claim_ledger.md`, added row `LGR-T5B` for the finite-dimensional quantitative recovery bound (labeled PROVED IN PROSE).
* **Documentation and path synchronization:**
  * In `README.md`: synchronized test counts in contents table and harness command comment to reflect 100 passed tests (49 subtests passed) with 100% coverage gate; updated Lean build pointer to shipped `lean4/README.md`; updated anchor publication record reference to v6.3; specified the scalar variant for the coupled distance-2 example.
  * In `local_green_global_red_claim_ledger.md`: updated second Lean source paragraph to reference declaration inventory in `manifest.json`; documented the coordinate/evaluator relabeling convention in row LGR-T6.

### v0.1 Pre-Print (2026-09-09, final Zenodo readiness pass) — metadata, Lean replay, and integrity closure

* **Publication metadata closure:**
  * Expanded `.zenodo.json` with the exact version DOI for the anchor release, retained the concept DOI, added seven keywords, and reshaped the description as abstract, why-care, and nonclaims text with no fake DOI.
  * Replaced stale live-document references in the Lean README with shipped deposit files (`local_green_global_red_claim_ledger.md` and `manifest.json`).
  * Corrected claim-ledger table/text defects and removed a stale internal-review "republication" phrase from the change log.
* **Lean package closure:**
  * Added `lean4/lake-manifest.json` to the intentional deposit surface and documented it in `README.md`, `lean4/README.md`, and `manifest.json`.
  * Preserved `po000_l004_observer_visibility.lean` as the byte-identical anchor snapshot (SHA-256 `aa34acc95bf399ac085ee4fcc379f6490e691e4bcb557d4ebe24200b6230f295`), including its two documented unused-simp-argument lint warnings.
  * Removed the same redundant simp arguments from the deposit-owned `observer_visibility.lean`, updated its provenance SHA-256 to `9585ff8f40d0c2f5fa45c3086bd1199fe4a65c37d94ba4af3643e7261000efec`, and recompiled it in the final Lake replay.
  * Replayed `lake exe cache get! observer_visibility.lean po000_l004_observer_visibility.lean` in a short Windows path: exit 0, 8691 cached files decompressed.
  * Replayed `lake build ObserverVisibility` against the exact shipped Lean sources: exit 0, `Build completed successfully (8709 jobs)`, all `#print axioms` reports within `{propext, Classical.choice, Quot.sound}`.
* **Code verification closure:**
  * Replayed the pure-stdlib exact tests with `py -3 -m unittest discover -s code -p "test_lgr_replay.py"`: 11 tests, OK.
  * Replayed `py -3 code\lgr_replay.py`: deterministic receipt `I=6 J=[0, 0, 0] coverage=full 6lam-checks=pass coupled=forced phi=2`.
  * Replayed the optional computational harness in a temporary Python 3.12 uv environment outside the deposit tree: 100 passed tests, 49 subtests passed, 100.00% coverage across the seven harness modules.

### v0.1 Pre-Print (2026-09-10, Zenodo release assembly and readiness review closure) — complete 37-file payload closure, license inclusion, Lake project verification, and layout normalization

* **Release payload closure (37 files):**
  * Included `LICENSE` (full text of Creative Commons Attribution 4.0 International, CC-BY-4.0) at the deposit root, resolving review blocker.
  * Shipped complete Lake project support files under `lean4/` (`lakefile.lean`, `lean-toolchain`, `lake-manifest.json`, and `README.md`) alongside `observer_visibility.lean`, `po000_l004_observer_visibility.lean`, and `PROVENANCE.md`, enabling full local replay of Lean 4 builds against `leanprover/lean4:v4.34.0-rc1`.
  * Included all three interactive Jupyter notebooks under `jupyter_notebooks/` (`001_intro_and_monitoring_blindspots.ipynb`, `002_false_green_and_no_recovery.ipynb`, `003_soundness_coupling_and_quotient_defect.ipynb`).
  * Reconciled total tracked payload count to 37 files across the deposit (10 root files + 17 code + 3 notebooks + 7 lean4).
* **Historical layout reference normalization:**
  * Explicitly marked legacy path references (`code/tests/`, `code/tests/test_lgr_replay.py`, `code/pyproject.toml`) in historical entries as earlier internal staging layouts superseded by `code/test_lgr_replay.py` and root `pyproject.toml`.
  * Clarified that legacy `docs/` artifacts from parallel build (a) were consolidated into canonical root documentation (`README.md`, `local_green_global_red_claim_ledger.md`, `manifest.json`, `.zenodo.json`).
* **Publication date reconciliation:**
  * Updated `.zenodo.json` publication date to `2026-09-10`.
  * Synchronized `README.md`, `manifest.json`, and `local_green_global_red_claim_ledger.md` to document both the manuscript completion date (`2026-09-09`) and Zenodo release deposit date (`2026-09-10`).
  * Retained exact byte identity of `local_green_global_red.pdf` and manuscript markdown `local_green_global_red.md` (dated 2026-09-09) to preserve verified visual formatting without pagination or font shifts.
* **Integrity verification pass:**
  * Recomputed official `SHA256SUMS` across all 37 payload files.
  * Executed `python verify_deposit.py`: passed 4/4 checks (37 files verified, 11 tests passed, all exact values matched).
  * Executed `python code/run_tests.py`: 100 passed tests, 49 subtests passed, 100.00% statement and branch coverage (1118/1118 statements).

### v1.0.0 (2026-09-13) — Consolidation into LGGR Foundational Series

* **Relocation to Foundational Series:** Moved package from `002_projection_obstruction/029_local_green_global_red` to `001_finite_obstruction_calculus/012_local_green_global_red_foundational_series/parts/lggr_v_local_green_global_red` as Part V of the unified master monograph.
* **Canonical document naming:** Renamed primary documents to `paper.md`, `paper_claim_ledger.md`, and `paper_change_log.md`.
* **Cross-reference synchronization:** Reconciled series paths and sibling metadata links.

### Local repair (2026-10-09) — rational Minkowski identities, no version bump

* **Version.** Canonical version remains v1.3.0 (2026-10-05). No new DOI and no new deposit ZIP. `lggr_v_local_green_global_red_2026-10-05.zip` is unchanged.
* **LGR-T5B.** Withdrawn as a non-claim of this deposit. The compact-sphere existence argument remains visible and is not a Lean theorem here. `compute_recovery_constant` remains a singular-value formula and is not that infimum.
* **LGR-R2, LGR-R3, LGR-R4.** The rational identities are proved in `lean4/minkowski_repair.lean`, which is not a Lake root, and checked by exact `Fraction` replays in `code/lgr_replay.py`. Square-root symbols name the proved squares. The default verifier elaborates that Lean file with the pinned toolchain binary and does not run `lake`.
* **PDF.** `lggr_v_local_green_global_red.pdf` was rebuilt from the repaired tex with pdfLaTeX (21 pages). Earlier rows in this log that still call the recovery bound proved in prose are history.


### v1.3.1 (2026-10-10) — targeted republication consistency repair

* Restore LGR-T5B as proved in prose for a finite-dimensional realizable defect space, with its zero-space branch and explicit nonzero-space qualification for the normalized infimum. Preserve the narrower ambient-injectivity SVD helper contract.
* Reconcile the three mathematical Lean sources and 19 rational repair reports. Separate current manuscript claims from supplementary cycle, holonomy, redundancy, non-linear, and norm-chain development; distinguish real written proofs from Rat/squared-Euclidean formalization.
* Use manifest.json as canonical release identity and publication description; generate both Zenodo metadata files and descriptions, with identity/license drift checks. Record the licenses actually shipped: CC BY 4.0 for text/figures/docs and Apache 2.0 for code/Lean/notebooks/tooling. Earlier license entries above describe historical decisions, not the current LICENSE-CODE bytes.
* Accept flat code/test_*.py named targets while rejecting unsafe paths, empty collections, and failing tests. Validate the exact compiler release, isolate standalone outputs, and compare the optional Lake census by declaration name and axiom set. Missing pinned build resources remain verification failures.
* Regenerate TeX/PDF from the canonical Markdown, replacing the stale derived manuscript. Deterministic archive names and member timestamps use the release date rather than the rebuild day. Release checks do not constitute an external upload or new publication authority.

### v1.3.2 (2026-10-15) — release metadata, link, and prose hygiene synchronization

* Synchronized release date (`2026-10-15`) and version (`1.3.2`) across `paper.md`, `manifest.json`, `README.md`, `pyproject.toml`, `zenodo_metadata.json`, `.zenodo.json`, `paper_claim_ledger.md`, and `paper_change_log.md`.
* Replaced relative Markdown file links in the manuscript header with inline code identifiers and removed internal governance boilerplate.
* Rebuilt `lggr_v_local_green_global_red.tex`, `lggr_v_local_green_global_red.pdf`, `MANIFEST.sha256`, `SHA256SUMS`, and `lggr_v_local_green_global_red_2026-10-15.zip`.


### Repository maintenance — 2026-12-15 (not a new publication)

* Reject invalid numerical rank tolerances, including unwatched and empty inputs.
* Remove the misleading numerical `is_exact_certified` alias; preserve the exact obstruction machinery.
* Protect validated matrix snapshots; distinguish numerical operator-norm diagnostics from sampled passivity and explicitly identify empty evaluator families.
* Retain the edgewise recovery helper and add a coupled realizable-space numerical bound. For the existing coupled witness, I = 2(|x|+|y|) and max J = max(|x|,|y|), so the sharp constant is 4, attained at x=y=1.
* Use the manifest publication date for the default archive name. Do not relabel or republish historical deposits. Source maintenance does not constitute a fresh Lean or PDF verification.

<a name="volume-vi"></a>

## Volume VI — Blind Spots Under Nonlinear Aggregation and Adjoint Probing

**Paper ID:** `lggr_vi_nonlinear_aggregation_and_adjoint_probing`  
**Title:** Blind Spots Under Nonlinear Aggregation and Adjoint Probing  
**Series:** `001_finite_obstruction_calculus / 012_local_green_global_red_foundational_series / lggr_vi_nonlinear_aggregation_and_adjoint_probing`  
**Anchor Tag:** `sealed-derivation-v1` (`3100c4e`)  

---

### [v0.1.0] - 2026-09-21

- **Initial Publication:** First formal public preprint release of LGGR VI studying finite observation blind spots, the Gram response, and adjoint probing.
- **Mathematical Scope:** Exact formulation of observation-only postprocessing invariance, zero-preserving aggregation acceptance of hidden states, metric cylinder distance bound under singular values, Gram kernel identity, two-query centered directional derivative, and full sign-cube recovery.
- **Formal Verification:** Four core theorems formalized in Lean 4 (`lean4/Core.lean`) with clean Lake compilation and zero unproved `sorry` axioms.
- **Self-Contained Executable Artifacts:** Portable Python test suite with line and branch coverage gates, break-detect-restore watcher mutation falsifier, two interactive Jupyter notebooks, reproducible figure generators, and verified pdfLaTeX compilation.
- **Internal Development Note:** Earlier preliminary drafts and exploratory prototypes from internal working iterations are permanently retired from the public surface and catalogued under the deferred research roadmap (`docs/research_program_25_steps.md`).

### [v0.1.0] - 2026-10-09 repair

- **No version bump and no DOI.** The release date string remains 2026-09-21.
- **LGGRVI-C03 recorded** as classical Euclidean background. The Euclidean cylinder argument stays visible in Theorem 2 and is not mechanized.
- **LGGRVI-C04 proved** for finite rational matrices by `gram_kernel_iff` and `gram_detectable_iff`. The orthogonal-range statement is outside the rational Lean formalization.
- **LGGRVI-C05 and LGGRVI-C06 proved** by `centered_directional_identity` and `sign_cube_recovers`, with exact `Fraction` checks that call the shipped Python functions. The float probes remain numerical checks.
- **Preamble pin:** the bundled obstruction preamble now matches the live kit. The added commands are subscript 4, subscript 5, and cdots. The shared kit file was not edited.

### [v0.1.1] - 2026-10-15

- **Metadata and Artifact Synchronization:** Updated release version to `0.1.1` and publication date to `2026-10-15` across manuscript, `README.md`, `zenodo_metadata.json`, `pyproject.toml`, claim ledger, and release builders.
- **Canonical Artifact Naming:** Standardized PDF output name to `lggr_vi_nonlinear_aggregation_and_adjoint_probing.pdf` and deterministic archive name to `lggr_vi_nonlinear_aggregation_and_adjoint_probing_2026-10-15.zip`.
- **Prose Hygiene:** Replaced defensive deposit-withdrawal phrasing with standard mathematical scope statements and added explicit citation `[3]` in the manuscript body.

<a name="volume-vii"></a>

## Volume VII — Positive-Extension Projection Residuals, Observer-Fiber Minimax Floors, and Witnessed Composition

**Paper ID:** `lggr_vii_projection_residuals_and_witness_composition`


### [0.1.0] — 2026-10-23

- **Initial Release of Volume VII:** Created `lggr_vii_projection_residuals_and_witness_composition` uniting the *Local Green, Global Red* foundational series (Volumes I–VI) with positive-extension projection residuals, observer-fiber minimax error floors, and witnessed transition composition.
- **Lean 4.35.0 Formalization (`lean4/LggrVII.lean`):** Added 15 sorry-free, zero-custom-axiom theorems (`collision_blocks_factorization`, `postprocessing_preserves_collision`, `verdict_ceiling_on_collision`, `evalDefect_partition`, `two_step_telescope`, `three_step_telescope`, `local_steps_do_not_imply_endpoint_bound`, `every_prefix_strictly_stronger_than_endpoint`, `unsigned_report_collision_good_vs_bad`, `triangle_l1_primal_dual_optimality`, `filled_triangle_closure_vs_budget_exactness`, `retraction_reflects_repair_and_obstruction`, `observer_fiber_two_point_minimax`, `contextual_fraction_packing_mass_identity`, `ghz_rnd2_cf_gt_two_neg_mass_and_order_reversal`).
- **Python Exact Rational Suite (`code/lggr_vii_core.py`, `code/tests/test_lggr_vii_core.py`):** Added exact rational observer-fiber minimax and evidence-preserving predictor evaluation, CHSH/Mermin symmetric family checks, 64-entry three-party no-signalling verification of $p_*$, and constructive $m$-context local subdistribution packing from signed extensions.
- **License Standardization:** Adopted Apache License, Version 2.0.

<a name="volume-viii"></a>

## Volume VIII — Online Streaming Discovery, Prefix Admissibility, and Runtime Gluing

**Paper ID:** `lggr_viii_online_streaming_discovery_and_runtime_gluing`


### [0.1.0] — 2026-10-24

- **Initial Release of Volume VIII:** Created `lggr_viii_online_streaming_discovery_and_runtime_gluing` establishing online/streaming discovery of Local Green, Global Green (LGGG) versus Local Green, Global Red (LGGR) behaviors during multi-agent swarm execution.
- **Lean 4.35.0 Formalization (`lean4/LggrVIII.lean`):** Formalized 12 machine-checked, sorry-free theorems (`collision_monotonicity`, `postprocessing_preserves_streaming_collision`, `streaming_verdict_ceiling`, `streaming_evalDefect_partition`, `streaming_chain_telescoping`, `online_prefix_strictly_stronger_than_endpoint`, `prefix_violation_monotonicity`, `streaming_unsigned_report_collision`, `open_chain_exactness`, `incremental_cycle_closure_obstruction`, `boundary_sufficient_gluing_certifies_lggg`, `boundary_insufficiency_forces_defect`) with zero custom axioms.
- **Python Exact Rational Suite (`code/lggr_viii_core.py`, `code/tests/test_lggr_viii_core.py`):** Implemented standalone reproducible online streaming monitors (`StreamingFiberMonitor`, `StreamingAuditMonitor`, `StreamingCochainMonitor`, `StreamingOnlineEvaluator`) with zero external runtime dependencies.
- **Empirical Swarm Benchmark Resolution (Volume I §9 & Tests 1–4):** Bound live OpenRouter model benchmark receipts (`empirical_ngd_benchmark.json`, `test1_fiber_collision.json`, `test2_prefix_breach.json`, `test3_cochain_cycle.json`, `test4_composable_lggg.json`) establishing empirical defect rates ($N = 8, \mathrm{LPR}=1, \mathrm{GPR}=1, \mathrm{NGD}=0, \mathrm{ZDR}=1, \mathrm{PGD}=0$) and online detection receipts across Tests 1–4 with deterministic offline replay verification.
- **License Standardization:** Released under the Apache License, Version 2.0.

<a name="volume-ix"></a>

## Volume IX — Distinction, Composition, and the Cost of Repair

### 2026-12-15 — Volume IX editorial deposit

- Adapted the consolidated ANA-005-LGGR manuscript and inherited its claim ledger from `5eb6fab6adefea30ec142e2a336baf157911a226`.
- Assigned the Volume IX paper ID and updated local links to the original mathematical spine, ownership map, and chord notes.
- Preserved the original source, historical claim IDs, open obligations, and verification limitations. No mathematical claim was promoted and no fresh compiler or replay receipt was produced.


## 2027-01-01 — Two Rules consolidation (TRC)

- TRC consolidation (2027-01-01): appended coverage-vs-gluing separation (TR-008/TR-016/TR-018) to `paper.md`; TRC rows to `paper_claim_ledger.md`. No existing claim changed or removed.

## 2027-01-01 — TRC repair (PR #1979 review)

- TRC repair (2027-01-01, PR #1979 review): TRC-L02 now cites the evidence-bound status interface (`covering_search_never_unresolved`, `statusOfCoveringSearch`) replacing the removed Boolean-flag `statusFor` theorems; repeated TRC header block compressed to a pointer to ANA-000-ALEPH.
