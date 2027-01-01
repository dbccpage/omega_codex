## 2026-12-28 — CODA pass III return audit corrections

AuthorityEffect: None.

Three wording corrections, each restoring a form the package or the series already fixes:

- `paper.md` head sentence: the CODA expansion read "Calculus of Obstruction, Descent, and Authorization"; corrected to "Authority". ANA-100 CODA-19 fixes the expansion as Authority and records the Authorization expansion as withdrawn.
- `paper.md` architecture table: the header "| Layer | Abbreviation | Layer / Component Name & Scope |" numbered GTLA as row 9 under a "Layer" header while the text states eight operational layers; header corrected to "| Runtime stage | Abbreviation | Component or architecture |", the form used in ANA-102, ANA-103, ANA-107 and ANA-108. No row content changed.
- `paper_claim_ledger.md` Paper Identity line: canonical version read "v1.0 Pre-Print"; corrected to "v1.0.1 Pre-Print", matching `paper.md` and this log's 2026-09-28 release candidate 1.0.1 entry.

Deposited PDF, TeX, and checksum manifests were not regenerated.

## 2026-12-15 — Aleph alignment fence

AuthorityEffect: None.

Source prose was aligned with ANA-666 One and with `fm/lean/Aleph`. No `Aleph.CODA` module was added. The deposited PDF, TeX, and checksum manifests were not regenerated. Those historical checksums no longer match this source. Candidate crosswalk rows are not `EXACT`. Declarations cited here were opened and not recompiled.

OR-T8 is a scope refusal, not an impossibility theorem. OR-T9 uses the FDA and GTLA standing vocabulary. The pairwise Boolean obstruction and the LGGR series are cited.

## 2026-09-28 — release candidate 1.0.1

Aligned manuscript, code, citation metadata, and rebuilt release artifacts after the review corrections. Historical versions and unresolved claim obligations remain recorded below.

Change Log — Omniversal Re-Presentation (CODA-OR): Re-Presentations Transport Rules

## 2026-09-27 — republication corrections

Include object/sieve/arrow target agreement in Lean HasAuthority with concrete invalid and valid regression examples. Retype OR-T9 as scope fence; narrow OR-T10 to external policy. Correct local proof/notebook/test pointers and use Lake version 1.0.0. Wrap chart display labels; regenerate TeX/PDF from canonical Markdown.

Verification results are recorded separately after execution; source edits alone do not close findings.
===================================================================================

--- yaml
title: Omniversal Re-Presentation (CODA-OR) Change Log
file_name: paper_change_log.md
file_location: omega_engine/research/published/001_coda/
status: Canonical
authority_effect: None
paper_id: CODA-OR
canonical_version: v1.0 Pre-Print
legacy_filename: paper.md
date: 2026-09-18
---

## 2026-09-23 — OR-T10 retyped; OR-T9 and OR-T4 notes (external review)

* **OR-T10** is retyped from THEOREM / MECHANIZED to DECLARED POLICY / HALT GUARD, withdrawn in place. Its cited file never exhausted a budget, and the "> 3.0 s" figure belonged to one app configuration. The ledger now cites two `apps/coda` tests that do exhaust a budget, typed CHECKED-FINITE.
* **OR-T9** loses its `apps/coda` citation, which tested empty-sieve refusal, a different property.
* **OR-T4** gains an implementer note: check $d_1 d_0 = 0$ before scoring $\Gamma_2$.
* `SHA256SUMS` and `MANIFEST.sha256` regenerated from the committed (LF) blobs. They were already stale for `paper.md` and `paper_claim_ledger.md` before this entry.

v1.0 Pre-Print (2026-09-18) — Deposit Audit Remediation & Claim Alignment
-------------------------------------------------------------------------

* **Claim Ledger Realignment:** Rebuilt active claim matrix in `paper_claim_ledger.md` directly around the manuscript's actual definitions (**OR-D1–OR-D4**) and eight theorem statements (**OR-T1–OR-T8**). Subsumed and moved legacy GTOR claims (GTOR-01 through GTOR-21) to an explicit Historical & Research Obligations appendix with No operational authority is conferred.
* **Title & Metadata Normalization:** Re-anchored canonical package title to `Omniversal Re-Presentation (CODA-OR): Re-Presentations Transport Rules` (version `v1.0 Pre-Print`, status `first public preprint`), synchronizing `paper.md`, `coda_or.tex`, `zenodo_metadata.json`, `CITATION.cff`, `README.md`, and `pyproject.toml`.
* **Target Binding Invariants:** Enforced strict target binding across `SupportArrow`, `SupportSieve`, and `ComparisonObject`: $\text{sieve.target} = \text{object.id}$ and $\forall u \in \text{arrows}, u.\text{target} = \text{object.id}$. Mismatched targets raise `ValueError` at construction.
* **Figure Script Target Repair:** Fixed teaching fixture target mismatch in `generate_figures.py` where `sieve_valid` targeted `X_valid` while the object was named `X_cert`. Each fixture object now binds strictly to its own designated sieve target.
* **Exact Rational Differential Matrix Entries:** Enforced scalar validation across all entries of $d_0$ and $d_1$ in `EnrichedEnvironment.__post_init__`, strictly raising `TypeError` on IEEE 754 floating point numbers, booleans, and sympy symbols.
* **Defensive Matrix Immutability:** Enforced immutable snapshot copies (`sympy.ImmutableMatrix`) in `EnrichedEnvironment` ($d_0, d_1$) and `DiagramDefectResult` (`raw_defect`, `boundary_image`, `repair_2cell`), preventing post-construction alias mutation from altering complex nilpotence or classification evidence.
* **Indeterminate Closure Refusal:** In `classify_diagram_square`, indeterminate closure ($d_1 \delta$ neither provably zero nor non-zero) raises `ValueError` rather than converting `None` to open defect.
* **Protected Skeleton Input Discipline:** Normalized `ProtectedSkeleton.elements` to an immutable tuple of non-empty strings. Replaced permissive `loss_ledger is None` check with validation requiring non-empty string ledgers; empty strings raise `SilentMutationRefusal`.
* **Standalone Package Decoupling:** Vendored `cochain_presentation.py` locally into `code/`, eliminating monorepo imports and removing `../../..` repository path escapes from `pyproject.toml`.
* **Interactive Notebook Assertions:** Added executable mathematical assertions to Jupyter notebooks `000` (pair gluing and incompatible countermodel), `001` (4-case square defect verification and exact repair equation), and `002` (empty support, missing terminalizer, mixed component refusals, and $L_1$ vs least-squares $L_2$ squared residual distinction). Executed all notebooks and committed output cells.
* **Isolated Figure Test Loading:** Updated `test_or_generate_figures.py` to use `importlib.util` isolated loading and verify semantic target-binding invariants behind the figure.

2026-09-12 — Koroviev Edge Case Critic & MUR/OR Auditor Modernization
-------------------------------------------------------------------

* Modernized primary monograph title to: `CODA-OR: Observer Relativity — Gluing criterion, pair compatibility, and observer-relative quotients` (version `v3.0.0`).
* Excised legacy occurrences of "General Theory of Omniversal Representation", un-scoped "General Theory", and sweeping metaphysical claims. Clarified observer relativity, pair compatibility, and observer-relative quotients.
* Reframed all 25 claims in `paper_claim_ledger.md` (GTOR-01 through GTOR-05 and all 20 body claims GTOR-1 through GTOR-21) with explicit hypotheses, proof mechanisms, precise defect bounds, and edge cases.
* Verified zero-float adherence: strictly exact rational arithmetic (`sympy.Rational` / `fractions.Fraction`) across all defect classifications and quotient distances; floats strictly forbidden.
* Resolved figure generation test collision with `importlib.util` isolated loading in `test_or_generate_figures.py`. Verified 100% clean test pass across all 23 tests in `mur/code` and `or/code`.

2026-07-27 — CODA-OR Rip-Papers & Lean Mechanization Audit
-------------------------------------------------------

* Added `5b Mechanism Inventory Table and complete Part A Paper Rubric.
* Verified Lean 4 mechanization with `lake build GtorCompletion` (0 `sorry`/`admit`, 0 custom axioms).
* Registered proof obligations on `proof_ledger_20260727.md`.
* Pinned Genesis derivation citations strictly to frozen tag `sealed-derivation-v1` (commit `3100c4e`) of `dbccpage/19L57G1`.

v1.0 (2026-07-25) — CODA Omega Tower Normalization
--------------------------------------------------

* Standardized primary paper identity as `CODA-OR — Comparison Envelope` (legacy file: `paper.md`, $\Omega\mathfrak{O}$, Layer 3).
* Established authority-support sieve $\operatorname{Supp}_{\mathsf{Auth}}(X) = \{u: A \to X \mid A \in \Omega_\chi, A \text{ has inhabited authority}, \chi_u \downarrow\}$.
* Title explicitly uses *Comparison Envelope* over omniversal representation.
* Consolidated in-body version history into this companion change log.

v0.1.0 (July 2026)
------------------

* Initial specification of Comparison Envelope ($\Omega\mathfrak{O}$).
