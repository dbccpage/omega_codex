<!-- Experiment-source controls, 2026-12-06. Not a release. The PDF, TeX, claim-ledger YAML, and deposit hashes were not regenerated. -->

# Change log: PO-033

## 2026-12-07: experiment-source matching fixtures in §3.4 (non-release)

- Replaced the open matching gap in §3.4 (`PO033-C6`, Edit 3) with performed
  first-fit greedy edge-coloring fixtures from `sources/004` (`PO-004`, Lemma 5.1)
  on $P_6$ (standard edge order, color classes $\{(0,1),(2,3),(4,5)\}$ and
  $\{(1,2),(3,4)\}$, largest matching size $3 \ge \lceil 5/3 \rceil = 2$),
  $K_{1,5}$ (largest matching $\{(0,1)\}$, meeting $\lceil 5/9 \rceil = 1$), and
  partial active set $\{(0,1),(3,4)\}$ on $P_6$, checking vertex-disjointness,
  active-set containment, and $(2\Delta-1)|M| \ge |A|$.
- Retained $K=24g^2$ (local incident interaction strength) as an open import and
  disjointness of the summed edges as a declared term (`AuthorityEffect: None.`).
- Non-release manuscript edit only: PDF, TeX, claim-ledger YAML, and deposit
  hashes were not regenerated.

## 2026-10-11: numerical-range review, version 1.0.1

- Prevented intermediate overflow in finite trapezoidal means; unrepresentable
  aggregates, areas and observable estimates raise `NumericalRefusalError`.
- Kept streaming state unchanged on refusal and exposed positive-error/zero-estimate
  violations as infinite ratios. Added nine focused regression cases.
- Replayed the pinned Lean 4.34.0 build and all 11 abstract audit declarations;
  retained their conditional scope and the historical report.
- Clarified the PO-000/PO-034 relationship. No Lyapunov feedback theorem,
  numerical trajectory certificate or operational authorization was added.
- Rebuilt derived paper and release artifacts; the earlier review and numerical
  observations retain their dated scope. No external deposit.

## 2026-10-02: in-place review repair, existing version 1.0.0

- Replaced contradictory certification claims with a conditional actual-defect
  theorem, initial mismatch term, explicit cluster-product decomposition, and
  clear numerical integration/quadrature limits.
- Corrected the retraction derivative's domain and ambient normalization;
  separated polar norm witnesses from best tangent approximation.
- Registered PO033-C6 with an explicit exact-edge lower-bound premise. Removed
  the unsupported global remainder constant and bond-dimension implication.
- Repaired residual timing, full correlated-cluster sensing, merge interval
  accounting, all-edge recomputation, feasible merge selection, synchronous
  cluster updates, periodic two-site counting, time origins, and input checks.
- Replaced the unreproducible benchmark table and broad Pareto/24-fold claims
  with six recorded, parameterized numerical reference comparisons.
- Cleared and repaired the reviewer notebook; added headless code-cell replay.
- Preserved the Lean proof sources, toolchain pin, lockfile, and stored axiom
  report; documented the abstract finite-sum scope and lack of a fresh audit.
- Aligned metadata authors, dates, code license, and package version. Corrected
  primary literature titles/journal coordinates.
- Hardened checksum and ZIP verification against missing payloads, wrong hashes,
  ambiguous paths, duplicates, and stale bytes. Regenerated TeX, PDF, manifests,
  and the existing dated archive. Fresh results are in `review_report.md`.

## 2026-10-01: original package snapshot

The original package supplied the manuscript, Python engine and 41 tests,
notebook, conditional discrete Lean project, build tools, two-tier manifests,
and dated ZIP. The pinned Lean toolchain is v4.34.0.

The 2026-10-02 review reproduced 41 passing tests and 98.17% statement coverage
before repair, but found stale archive/PDF content and correctness gaps outside
those tests. Earlier descriptions of a certified solver, adaptive
acceptance/rejection protocol, full continuous-time mechanization, and verified
Pareto superiority were not established by the supplied artifacts. They are
superseded by the scoped current manuscript and claim ledger. This history does
not assert that a Zenodo publication occurred.

