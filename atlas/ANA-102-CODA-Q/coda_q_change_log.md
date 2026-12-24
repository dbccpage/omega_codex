## 2026-12-15 — Aleph alignment fence

AuthorityEffect: None.

Source prose was aligned with ANA-666 One and with `fm/lean/Aleph`. No `Aleph.CODA` module was added. The deposited PDF, TeX, and checksum manifests were not regenerated. Those historical checksums no longer match this source. Candidate crosswalk rows are not `EXACT`. Declarations cited here were opened and not recompiled.

The exact finite track is separated from the analytic track. Ordinary uniform continuity is not an executable modulus. Aleph Completion.lean is not metric completion. CODA-Q is not a quantum reading.

## 2026-09-28 — release candidate 3.1.1

Aligned manuscript, code, citation metadata, and rebuilt release artifacts after the review corrections. Historical versions and unresolved claim obligations remain recorded below.

## 3.1.0 — 2026-09-27 — current metric-completion package

The current paper is metric completion and midpoint enclosure. Reconciled its identity across active files, replaced obsolete quarantine/quantum summaries and nonexistent APIs with current references, corrected the standalone test command, and narrowed Q-AUTH1 to the actual local sum/guard declarations. Retained the old ledger as explicitly historical provenance. Sample mappings are immutable and the zero distance of a midpoint to itself is named midpoint_self_distance; error_bound remains the half-width bound for the enclosed point. Added exact-scalar/immutability/figure-CLI regression targets. Stored outputs and old build claims do not constitute a fresh replay of this revision.

---

Change log — paper
==================

paper: coda_q.md
programme: 001_coda
authority_effect: None

| Date | Change | Actor |
|------|--------|-------|
| 2026-07-24 | Change log companion created (estate §5c layout repair). No claim status change. | lib-coda-librarian |
| 2026-09-12 | Publication readiness & quantum foundations audit pass: finite quantum obstruction calculus scoping, discrete projector decompositions, exact state defect bounds, claim hygiene, zenodo metadata. | worker_q_csq_foundations |

**Note.** Version history and release notes live only here — not in the paper body or claim ledger.

2026-07-25
----------

* Claim-ID body index packaging: ensure every ledger claim ID appears as a body substring.
* AuthorityEffect None; no OPEN→PROVED flip.

2026-07-26 — Absorb 008 dual-home shell `010_information_q_and_gtoc`
--------------------------------------------------------------------

* Absorbed thin runtime dual-home packaging from `008_engine_runtime/010_information_q_and_gtoc.md` (Information, Q & GTOC).
* Source triple parked under `008_engine_runtime/_support/absorbed_to_001_coda/`.
*  Packaging only — no OPEN→PROVED, no GlobalGreen.

2026-09-12 — Publication Readiness & Quantum Foundations Audit Pass
-------------------------------------------------------------------

* **Finite Quantum Obstruction Calculus Scoping (§8.5, Q-A10a–c):**
  * Strictly scoped quantum obstruction calculus to finite-dimensional Hilbert spaces $\mathcal{H} \cong \mathbb{C}^d$ ($d < \infty$).
  * Formalized discrete orthogonal projector decompositions (PVMs): $\sum_{i=1}^k \Pi_i = I_d$, $\Pi_i \Pi_j = \delta_{ij} \Pi_i$.
  * Formalized exact state defect bounds: normalized trace distance $D_{\mathrm{tr}}(\rho, \sigma) = \frac{1}{2}\|\rho - \sigma\|_1 = \max_{0 \le \Pi \le I_d} \operatorname{Tr}(\Pi(\rho - \sigma))$ with discrete dual witness $W = \Pi_+ - \Pi_-$ certifying zero duality gap.
  * Established strict finiteness fence against ungrounded continuum overclaims (infinite-dimensional $C^*$-algebras, continuous spatial fields, continuous path integrals remain unadmitted Q-debts).
* **Claim Hygiene & Hype Excision:**
  * Excised all forbidden hype verbs ("proves", "merely", "guarantees") across `coda_q.md` and `coda_q_core.py`.
  * Confirmed zero deprecated "General Theory" phrases throughout package.
* **Claim Ledger Refinement (`coda_q_claim_ledger.md`):**
  * Attached explicit hypotheses and exact discrete bounds to QM residual-density claims (`Q-A8t`–`Q-A8ad`) and `Q-A10`.
  * Registered `Q-A10a` (discrete projector scoping), `Q-A10b` (exact state defect bounds), and `Q-A10c` (continuum non-promotion fence).
* **Package Infrastructure & Verification:**
  * Added `DiscreteProjectorDecomposition` and `StateDefectBound` to `coda_q_core.py`.
  * Updated `README.md` with publication architecture and test commands.
* No authority constructor added; no `OPEN` $\to$ `PROVED` status flips.
