# Change log

## Version 1.2.5 — 2026-10-15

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

## Version 1.2.4 — 2026-10-15

- Synchronized publication version (`1.2.4`), release date (`2026-10-15`), and author metadata (`Jeremy H. Carroll`) across the canonical manuscript, LaTeX/PDF build, `README.md`, `zenodo_metadata.json`, `docs/descriptions.md`, and companion ledgers.
- Consolidated the finite witnesses for diagnostic count rows and carrier-kernel rows `I1`–`I7` into the dated release archive `lggr_i_evaluated_path_kernels_2026-10-15.zip`.

## 2026-10-09 — Finite witnesses for the diagnostic count rows

- `EPKMetrics.failure_partition_holds` and `ngd_below_failure_given_both_witnesses` check the global-failure split and the strict NGD gap on finite samples. `code/tests/test_finite_theorem_witnesses.py` calls those functions and the existing metric and carrier checks.
- F4 is a computed fixture on those Python instances. It is not a Lean theorem.

## 2026-10-09 — Finite Python checks for carrier-kernel rows I1–I7

- `code/carrier_kernel_census.py` evaluates the collapsing-carrier demo used by the Lean development: a varying target misses every carrier-bounded evaluator, carrier-bounded verdicts agree on a collision, the local product is constant on that joint class, the mixed locally green pair has defect `-1` and a pass gap of 1, a downstream judge cannot separate the collision, a constant global verdict factors, and the mixed global verdict does not.
- The deposit coverage gate includes this module.

## Version 1.2.3 — 2026-09-15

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

## Version 1.2.2 — 2026-09-15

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

## Version 1.2.1 — 2026-09-11

- Separated action, proposal-cost-risk, and hybrid residual modes.
- Corrected normalized Product-of-Experts behavior.
- Added strict invalid-mode and coefficient checks.
- Expanded the finite G1 representation and detector-warning tests.

## Earlier development

Versions before 1.2.1 developed the finite defect identities, Python
implementation, Lean modules, figures, and notebook curriculum. Their detailed
engineering history remains in repository history rather than the public
release narrative.
