# Placement map — Discovery/Pfp pieces 1, 1.1, 2, 3

AuthorityEffect: None. Base `cf80c893245e0de65906f4d519d406d766444569`.
Ledger: `CLAIM_LEDGER.tsv`, 665 rows, canonical IDs unique
(`<unit>:<source_claim_id>#<k>`; source IDs preserved verbatim and
not unique). Relationship, source verification, and formalization
record are separate fields. (Piece-2 PLACEMENT counts understated
CONDITIONAL by 3 — 470 printed vs 473 in the ledger; corrected
here from the ledger itself, piece 3.)

## Counts

Relationship: CONDITIONAL 481, EXTERNAL 59, NOT_PORTED 48,
OPEN 42, COUNTEREXAMPLE 31, EXACT 3, GENERALIZATION 1.
Formalization: kernel-checked 26 rows (EXACT 16, SPECIALIZATION 3,
PARTIAL 7), owned-external EXACT 3, none 636. Source
claims stay unchecked-by-us wherever the Lean residue is weaker
(PARTIAL / SPECIALIZATION rows); checking a ledger's labels does
not promote its claims. Values `unchecked` wherever numeric
outside the slices.

Inventory depth (current ledger): ledger+paper 321,
ledger+monograph 264, full-body 58, ledger(stub)+paper 20 (stub
rows reclassified NOT_PORTED — shared harness table, not paper
claims), listing-only 2 (publication/tools). All pfp
000–021 paper bodies, operads paper.md, and non_pfp monographs
001–016 have now been fetched; depths are recorded per row.

## Placement by claim group

- **Joins existing owner (do not rebuild):** 012 §3A atomic parts
  01A1/01A2/01A4 → ProposalAdmissionBridge (EXACT, statement
  verified piece 1.1); adequacy/coarsest refinement →
  TransformationDescent/ObservationalAdequacy; authorization
  adequacy → AuthIncompleteness; scoped authorization →
  ScopedAuthorization; detector admission → DetectorAdmissionLemmas;
  receipt licensing → ReceiptAdmission; static signature
  quotient/factorization and finite representative construction →
  Compression/SummarySufficiency (statement-read piece 3).
- **Owner-recovery required (not EXACT):** 01A3 representative
  construction, 01A5 coarsest partition, 01A6 minimum cardinality.
- **New Discovery/Pfp-local, pending Jeremy's review:** piece-1
  core (pipeline/scan/scope/sort separation), piece-2 core
  (014 decode/encode/recovery/fuel/antibody/binding), piece-3 core
  (016 partial-action/cost exact quotient, future profile,
  signature splitting). Promotion homes if accepted: pipeline/scope
  near ProposalAdmissionBridge; sort separation near
  AuthIncompleteness; re-entry/fuel has no current owner
  (DeclarationOwners search, 0 hits) — new module or
  Discovery-local, Jeremy's call; future-faithful compression
  beside Discovery/ObservationalAdequacy as its dynamic/cost
  extension. Import wiring into `Aleph.lean`/lakefile is a
  promotion step (outside Pfp scope).
- **GENERALIZATION row settled (piece 3):** 016 stability =
  adequacy for every totalised action plus fibre-constant label,
  enablement, and enabled cost; strictly stronger than Discovery
  adequacy (cost countermodel). Genuine generalization, not an
  instance, not owned. See OWNER_RECOVERY.md piece-3 diffs.
- **Extends owner (queue):** 015 gluing (JointReports
  statement-read: readout only, gluing residue stands); 003
  calibration extends DetectorAdmissionLemmas; non010 seven-guard
  extends AuthIncompleteness (guard Terms priced).
- **External, owned elsewhere:** operads OP/WOL-OP/SW rows
  (OP-22/23/24 NONCLAIMs NOT_PORTED); S(n)/MSS-N grammar; classical
  Lp/Schatten/spectral analysis (analytic Terms priced; finite
  matrix certificates source-claimed). 017 Theorem 3 operad ideal
  EXTERNAL, licence check before reuse.
- **Not ported, with reason:** empirical/model-pilot rows, guides,
  archive audit, harness study (019 NOT_RUN; 019-08/09 nonclaims),
  workflow design, publication/tools, unexecuted channels,
  018 six-operation trace (finite test evidence, not a theorem),
  stub-ledger harness rows, 016 bounded-context campaign
  (NOT_RUN; enablement shape only formalized).
- **Open:** 42 rows, incl. AF-07/08/09, 012 premises F01–F06,
  014 native adapter, 019 measured effects, 016 Appendix S
  adversarial model and native Source-25 target. Piece 3 does
  not close them.

## What pieces 1–3 do not establish

Checker completeness/usefulness (refuse-all is sound), natural-
language adequacy, producer authentication, operational authority
or guard satisfaction, empirical/model performance, analytic
claims, C₁₀/OP-18 correctness, Woland v013 conformance, adapter
construction, scheduler/wall-clock behaviour, stochastic or
hidden-state faithfulness, a physical observer, splitting
termination/`|X|-1` bound in Lean (priced counting Term, owners
cited; finite controls only), general cycle-erasure/simple-path
optimum in Lean (controls + source replay), quotient-carrier
isomorphism without section data, or that any CONDITIONAL row's
hypotheses match its candidate owner's. Finite-checkable
statements are separate from analytic Terms;
dynamics/hamilton_jacobi/commutators untouched.

## Ordered queue

1. **Local-to-global gluing (015 + non004):** pairwise-agreement
   bijection, uncovered-variable boundaries, LGGR distinction.
2. **Detectors and custody (003 + 004 + non011).**
3. **Authority series (non010–016):** seven-guard predicate,
   non-impersonation, finite authority; task/witness binding
   mechanism for ScopedChecker priced here.
4. **Finite obstruction calculus (pfp001/002 + non001–003,009).**
5. **Selection/control diagnostics (non006–008):** continuation-
   stable equivalence (largest), residual inequalities priced.
6. **Operadic composition interface (018 + operads):** OP-18/C₁₀
   binding only, licence check first.
7. **Channels, frontier, workflow mathematics (017/020/021):**
   statement-level residue; 017 Theorems 1–12 now ledgered,
   empirical assertions not revalidated.
