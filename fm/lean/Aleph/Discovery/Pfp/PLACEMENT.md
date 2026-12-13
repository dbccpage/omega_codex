# Placement map — Discovery/Pfp pieces 1, 1.1, 2

AuthorityEffect: None. Base `cf80c893245e0de65906f4d519d406d766444569`.
Ledger: `CLAIM_LEDGER.tsv`, 649 rows, canonical IDs unique
(`<unit>:<source_claim_id>#<k>`; source IDs preserved verbatim and
not unique — 579 unique source IDs). Relationship, source
verification, and formalization record are separate fields.

## Counts

Relationship: CONDITIONAL 470, EXTERNAL 59, NOT_PORTED 47,
OPEN 40, COUNTEREXAMPLE 26, EXACT 3, GENERALIZATION 1.
Formalization: kernel-checked 12 rows (EXACT 8, SPECIALIZATION 2,
PARTIAL 2), owned-external EXACT 3, none 634. Source claims stay
unchecked-by-us wherever the Lean residue is weaker (PARTIAL /
SPECIALIZATION rows); checking a ledger's labels does not promote
its claims. Values `unchecked` wherever numeric outside the slices.

Inventory depth after fetch-repair: ledger+paper 321,
ledger+monograph 264, full-body 37, ledger(stub)+paper 20
(stub rows reclassified NOT_PORTED — shared harness table, not
paper claims), listing-only 2 (publication/tools). All pfp
000–021 paper bodies, operads paper.md, and non_pfp monographs
001–016 have now been fetched; depths are recorded per row.

## Placement by claim group

- **Joins existing owner (do not rebuild):** 012 §3A atomic parts
  01A1/01A2/01A4 → ProposalAdmissionBridge (EXACT, statement
  verified piece 1.1); adequacy/coarsest refinement →
  TransformationDescent/ObservationalAdequacy; authorization
  adequacy → AuthIncompleteness; scoped authorization →
  ScopedAuthorization; detector admission → DetectorAdmissionLemmas;
  receipt licensing → ReceiptAdmission.
- **Owner-recovery required (not EXACT):** 01A3 representative
  construction, 01A5 coarsest partition, 01A6 minimum cardinality.
- **New Discovery/Pfp-local, pending Jeremy's review:** piece-1
  core (pipeline/scan/scope/sort separation) and piece-2 core
  (014 decode/encode/recovery/fuel/antibody/binding). Promotion
  homes if accepted: pipeline/scope near ProposalAdmissionBridge;
  sort separation near AuthIncompleteness; re-entry/fuel has no
  current owner (DeclarationOwners search, 0 hits) — new module
  or Discovery-local, Jeremy's call. Import wiring into
  `Aleph.lean`/lakefile is a promotion step (outside Pfp scope).
- **Extends owner (queue):** 016 quotient extends Discovery
  adequacy (GENERALIZATION, proposed/unverified; Compression/
  SummarySufficiency static part owned, statement-read piece 2);
  015 gluing (JointReports statement-read: readout only, gluing
  residue stands); 003 calibration extends DetectorAdmissionLemmas;
  non010 seven-guard extends AuthIncompleteness (guard Terms priced).
- **External, owned elsewhere:** operads OP/WOL-OP/SW rows
  (OP-22/23/24 NONCLAIMs NOT_PORTED); S(n)/MSS-N grammar; classical
  Lp/Schatten/spectral analysis (analytic Terms priced; finite
  matrix certificates source-claimed). 017 Theorem 3 operad ideal
  EXTERNAL, licence check before reuse.
- **Not ported, with reason:** empirical/model-pilot rows, guides,
  archive audit, harness study (019 NOT_RUN; 019-08/09 nonclaims),
  workflow design, publication/tools, unexecuted channels,
  018 six-operation trace (finite test evidence, not a theorem),
  stub-ledger harness rows.
- **Open:** 40 rows, incl. AF-07/08/09, 012 premises F01–F06,
  014 native adapter, 019 measured effects. Piece 2 does not
  close them.

## What pieces 1–2 do not establish

Checker completeness/usefulness (refuse-all is sound), natural-
language adequacy, producer authentication, operational authority
or guard satisfaction, empirical/model performance, analytic
claims, C₁₀/OP-18 correctness, Woland v013 conformance, adapter
construction, scheduler/wall-clock behaviour, or that any
CONDITIONAL row's hypotheses match its candidate owner's.
Finite-checkable statements are separate from analytic Terms;
dynamics/hamilton_jacobi/commutators untouched.

## Ordered queue

1. **Future-faithful compression (016):** cost/enablement/successor
   quotient iff, coarsest stable refinement with split bound,
   through Discovery adequacy. Owner diff done piece 2.
2. **Local-to-global gluing (015 + non004):** pairwise-agreement
   bijection, uncovered-variable boundaries, LGGR distinction.
3. **Detectors and custody (003 + 004 + non011).**
4. **Authority series (non010–016):** seven-guard predicate,
   non-impersonation, finite authority; task/witness binding
   mechanism for ScopedChecker priced here.
5. **Finite obstruction calculus (pfp001/002 + non001–003,009).**
6. **Selection/control diagnostics (non006–008):** continuation-
   stable equivalence (largest), residual inequalities priced.
7. **Operadic composition interface (018 + operads):** OP-18/C₁₀
   binding only, licence check first.
8. **Channels, frontier, workflow mathematics (017/020/021):**
   statement-level residue; 017 Theorems 1–12 now ledgered,
   empirical assertions not revalidated.
