# Discovery/Cogops — pieces 1–9 + promotion pass

## Promotion pass (Jeremy-authorized, 2026-12-13)

Merged current main into branch (clean merge commit, no
force/rebase-rewrite; main moved during pass, Pfp wiring and
pieces 1-9 merged to main by Jeremy ff1ddfa8/cc4b1c4f; this
promotion delta is a follow-up PR against current main). Wired
the 8 Cogops modules into `fm/lean/Aleph.lean` import lines
155–162, after Pfp ChannelsFrontier; no lakefile change (Aleph lib
`roots=["Aleph"]`); modules stay in the Discovery/Cogops annex,
no relocation. Counting consolidation: Handoff alias
`profile_counting_bound` retired, callers use single owner
`Priced.profile_counting_bound` directly. Owner imports:
`RefineOrCreate.Obstructed`/`Factors` are now abbrevs of
`Aleph.Obstruction.O`/`Factors` (bodies verified identical);
`Adequate` stays local (no Obstruction/Refinement owner; equals
InstitutionRecovery.FiberConstant, aliasing fenced), Priced
`Refines` stays local (aliasing imports heavy FiberDescent
closure), Joint-shaped Cogops theorems are not owner
restatements. Verification: isolated lake build 8 modules PASS
both Lean 4.33.0 (pin) and 4.35.0; joint import PASS both;
co-import 8 Cogops + 10 Pfp + 5 Discovery-root modules (21-module
transitive closure fetched at main) PASS both, no collisions;
axiom audit 237/237 decls both toolchains, sorryAx 0, nothing
beyond standard trio (two footprints gain Classical.choice on
4.35.0, pre-existing); all 8 control suites rerun PASS 339,156;
ledger 152 rows/14 cols/0 malformed, verification tally
corrected supplied 90/mixed 53/kernel-checked 9/unchecked 0.
Import boundary: checker mechanics verified, wiring lines cannot
violate it (Cogops-only stub exit 0, negative control flags
Mathlib/unresolved); full-tree checker + aggregate
`lake build Aleph` NOT run (no full checkout) — CI pr-fast route
runs the checker, result unreadable via connector (403).
CI failures pre-existing at main by tree evidence
(`omega_engine/` absent at main yet referenced by pr-fast;
zip.ts at moved path); not repaired here. Totals after
consolidation: **236 principal theorems + 1 helper, 339,156
controls, ledger 152 rows.** Merge remains Jeremy's call.
Sections below are piece-by-piece history; counts there are as
of their piece unless updated.

Piece-by-piece expansion of `fm/lean/Aleph/Discovery/` from
`atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS/`, staged entirely
under `Discovery/Cogops/` (sibling expansions own the Discovery root
and `Discovery/Pfp/`). Additive only; manuscripts untouched.
**AuthorityEffect: None.** Review/merge stay Jeremy's.

Base: `main` = `cf80c893245e0de65906f4d519d406d766444569`
(re-verified second-review remediation; reviewed head `218585ba`).
COGOPS at base: **58 directories (50 numbered 010–248 + 8
unnumbered) + 9 top-level files**.

## Architecture spine (second-review frame)

| Layer | Object | Status |
|---|---|---|
| Difference | witnessed distinction | owned/assumed as data |
| Obstruction | report equality + demand inequality | **closed**: owned `Aleph.Obstruction.O/Factors`; crosswalk only |
| Adequacy | demand descends through report | **closed**: owned fibre iff; `adequacy_dichotomy` disjunctive, not operational calculus |
| Refinement | kernel inclusion, least distinguishing | owned `Aleph.Refinement.joint_least`; priced divergence built local |
| Retention | distinctions preserved across transitions | **built local**: `SummaryDecidesAll` future-profile counting, retry/panel/chain/capacity/teaching; atomicity open |
| Capacity | distinguishable future profiles | **built local**: shared `profile_counting_bound`; pigeonhole owner `ReportCapacity.fin_pigeonhole` |
| Price | explicit cost functional + comparison class | **built local**: `PricedRefinement.lean`; least-distinguishing ≠ cheapest retained |
| Admission | permitted transitions / mandate | **built local bounded** (piece 4): admission predicate + gate ladder; who may admit is a Term; `AuthorityEffect: None` |
| Optimization | minimum price among adequate admitted | **built local bounded**: admitted minimum exists; cheapest adequate may be inadmissible; Rat nonattainment |
| Handoff | retention sufficient for future demands | **built local, bounded**: reusable-summary model; durability/admission open |

Nothing here identifies with a canonical two-rule calculus or an
S^n promotion. Standalone restatements stay fenced Discovery-local
pending statement-level diff against owners and Jeremy's review.

## What pieces 1–9 deliver

- `CLAIM_LEDGER.tsv` — 152 rows, all 58 dirs + 9 top files + 8 built
  slices (COG-145–152; COG-152 carrier/transport residue). Relationship and verification are separate columns;
  compound rows carry `kernel_checked_component` /
  `finite_exhaustive_component` / `supplied_component` /
  `open_component` fields (COG-R2-05) and mixed verification
  status — no compound inherits its strongest component.
  Fetch-repair (piece 2) fetched listings + principal text/ledger
  for all 47 dirs 120–248 + unnumbered, serialized throttled, no
  429; `supplied-via-index` rows went 41 → 0, `unverified-lead`
  48 → 4. Depth per row is fenced (subdirs/sources often unfetched).
- `OWNER_RECOVERY.md` — owners recovered before building, updated
  piece 2: `DeclarationOwners.tsv` fetched, `CriterionLE` located
  outside Aleph proper, G4 warrant/handoff/retention owners fetched
  statement-level.
- `RefineOrCreate.lean` — adequacy dichotomy + operational
  transition classification + retention + carrier-map erasure /
  injective embedding + witness. 27 theorems, Init-only,
  kernel-checked Lean 4.35.0 (22 axiom-free, 5 propext-only).
- `PricedRefinement.lean` — piece 2: 030 side-information bound
  (necessity general finite form + *conditional* sufficiency;
  general finite iff owed, COG-R2-03), cheapest-adequate finite
  and Nat-family existence (well-ordering, COG-R2-04),
  non-uniqueness, Rat nonattainment, least-distinguishing ≠
  cheapest counterexample + monotone-price bridge, budget
  monotonicity, near-misses. 20 theorems, kernel-checked Lean
  4.35.0 (10 axiom-free, 5 propext-only, 5 standard Classical
  trio via core counting, disclosed). Cost functionals +
  comparison classes explicit; no quantitative claim without both.
- `HandoffRetention.lean` — piece 3: reusable-summary
  `SummaryDecidesAll` future-profile state/width counting
  (COG-R2-01; assigned-context form retained as specialization,
  converse refuted), retry D+f with D=0 boundary, fixed-panel
  distance criterion both directions, separating-family lemma,
  chain majority attribution — majority = parity, clean none,
  single flip exactly one exceptional desk (COG-R2-02) +
  indistinguishability (222), capacity exchange + masked
  receipts (229), teaching-desk separation (228). 34 theorems (35 before promotion alias retirement),
  kernel-checked Lean 4.35.0 (historical 35-declaration footprint:
  18 axiom-free, 6 propext-only, 5 propext+Quot, 6 standard Classical trio;
  the retired alias is excluded from the current count).
- `WarrantMandate.lean` — piece 4: admission/optimization
  (admitted minimum exists; cheapest adequate may be
  inadmissible; no admitted adequate example), 230 overlap
  bounds/dockets/count splits, 242 restricted-family witness
  counterexample (transfer itself owned by
  `BenchmarkWarrant.lean`, withdrawn not rebuilt), 150 gate
  ladder admission instance, 243/244/231 fixtures. 20 theorems,
  Init-only, kernel-checked Lean 4.35.0 + 4.33.0 (6 axiom-free,
  9 propext-only, 2 propext+Quot, 3 standard Classical trio).
- `StoppingDisclosure.lean` — piece 5: stopping/disclosure
  (223/233). Regret table from payoff reconstruction, ski-rental
  additive correspondence on restricted seasons (+ boundary
  counterexample), two-probe deterministic 2 vs private mixture
  8/9 (primal/dual, integer-mixture lower bound), public price
  min(H,V-1), H=1 certificate, Rat disclosure curve
  upper/dual-lower/plateau/floor/breakpoint, unequal-rates
  average counterexample. 31 theorems, Init-only, kernel-checked
  Lean 4.35.0 + 4.33.0 (4 axiom-free, 2 propext, 6 propext+Quot,
  19 standard Classical trio via grind/Rat, disclosed).
  General-H value is controls (H≤8, V≤12) + supplied, not
  kernel-claimed; priority open.
- Controls (exact, evidence-classed): `controls_refine_or_create.py`
  6,492 checks; `controls_priced_refinement.py` 146,643 checks;
  `controls_handoff_retention.py` 15,941 checks (15,920
  finite-exhaustive, 18 witness, 3 sanity);
  `controls_warrant_mandate.py` 44,077 checks (44,061
  finite-exhaustive incl. lookup-price decision-tree DP,
  15 witness, 1 sanity); `controls_stopping_disclosure.py`
  22,068 checks (22,042 finite-exhaustive, 25 witness, 1 sanity).
  `controls_darkening.py` 2,802 checks (2,781 finite-exhaustive,
  19 witness, 2 sanity); `controls_lp_bell.py` 99,947 checks
  (99,883 finite-exhaustive, 59 witness, 5 sanity);
  `controls_carrier_transport.py` 1,186 checks (1,168
  finite-exhaustive, 17 witness, 1 sanity).
  Total 339,156 exact checks, 236 principal theorems + 1 helper.
- `Darkening.lean` — piece 6: darkening comparison classes
  (234–246 + institutional_darkening). Owner recovery found
  234–244 owned (InstitutionalCorrectionModel fixtures,
  ObserverCompletion panel/path/marginals, InstitutionRecovery
  decodability, canonical FiberDescent/FiberWidth width — no
  panel ban or path/union bill there); fixtures not rebuilt.
  Residue built: recoverable-count antitonicity under coarsening,
  three-case minimality for the 2-1-0 drop (Rust search only in
  estate), multiplicity/window/pin/joint-ban/bill/support-vs-
  distribution/denominator/family class flips, publication-count
  independence (236, no formal owner), numeric union bill 3,
  distributional marginal extension, empty-sample
  unidentifiability (246). 27 theorems, Init-only, Lean 4.35.0 +
  4.33.0 (11 axiom-free, 1 propext, 3 propext+Quot, 12 Classical
  trio via Classical count, disclosed). 245/246 counts remain
  supplied/not-ported as evaluator/prevalence claims.
- `LpBell.lean` — piece 7: LP/Bell recompute. Owner recovery
  (main `49e1c47d`) found most finite values already owned in
  fm/lean (ContextualFractionCertificates five defect fixtures +
  CF packing/5×5/3×3, ChshRepairFloor repair floor/isotropic line,
  CfNegativeMassFixtures p*/Q_{5/8}, DecoderMinimax 112/143,
  RationalRepairMinima annulus 9) — cited, not rebuilt. Residue
  built: Rat weak duality + certificate optimality, equality-form
  Farkas/ray soundness (+ base-point-essential counterexample),
  Bool certificate checker soundness/refusal, normalization
  bridges d(e) unhalved vs R_π halved (uniform CHSH R=d/8:
  PR 2↔1/4, near 4/5↔1/10, boundary 1/25000000↔1/200000000),
  isotropic R/N arithmetic, signed negative-mass identity,
  full-support 17/40 table, finite TV transfer. Deterministic
  PR win count is 1 or 3 (always-3 refuted, kernel + controls).
  42 theorems, Init-only, Lean 4.35.0 + 4.33.0 (1 axiom-free,
  41 standard Classical trio via grind/Rat, disclosed). Kernel
  `decide` on Rat sums is blocked by normalization on both
  toolchains; concrete certificates discharge by `grind`
  hypotheses + exact Python checker. Strong duality/attainment,
  integral local model, Tsirelson/POVM, quantum realizability/
  unboundedness, real-parameter lines, censuses (656/55/60,
  +75/256, 78 certs) stay supplied analytic Terms.
- `CarrierTransport.lean` — piece 8: carrier/transport + 080
  residue (COG-069–081). Owners cited not rebuilt: factorization
  iff (FiberWidth/ObserverBridge, empty-demand boundary), joint
  least, join/common-invariant halves, obstruction transport
  under squares (RestrictionTransport), aligned/misaligned
  fixtures, WTFATA acceptance/no-universal fixtures. Residue:
  adequacy across a carrier map needs both alignment squares +
  surjectivity (each hypothesis refuted alone: nonsurjective,
  report-only, demand-only, injective-only counterexamples),
  transport composition, join-quotient universal property iff,
  general lawful transport (kernel necessity, acceptance
  blocking, image-level insufficiency — Candidate 11 refuted
  form), permuted-channel characterization, general
  no-universal-interpretation, rigid-bridge uniqueness
  (Candidate 7 proved), input insufficiency generalized.
  Alignment priced as Term; prose 5-component transport vs
  mechanized map+interp/op/accept — syntactic/dimensional/gauge
  unmechanized. 080 counts recomputed in controls (ordered
  nonconstant partition pairs: 6/6, 84/120, 6/16, 90/196).
  35 principal theorems (36 decls incl. helper; 24 at piece 8,
  +11 structured-rigidity piece 9), Init-only, Lean 4.35.0 + 4.33.0 identical axiom
  footprints for the original 24 piece-8 theorems (15 axiom-free,
  6 propext, 1 Quot, 1 propext+Quot, 1 Classical trio). Manuscripts read at head `131ebb8b`, blobs
  pinned; base identity unverified. Candidate 6 convergence and
  corrected Candidate 11 global-extension criterion open.
- `PLACEMENT_MAP.md`, `VERIFICATION.md` — placement, queue, receipt
  incl. review remediation item-by-item and CI inheritance evidence.

## How to verify

```sh
elan run leanprover/lean4:v4.35.0 lean RefineOrCreate.lean
# HandoffRetention imports PricedRefinement (shared counting owner):
mkdir -p /tmp/cogops_build/Aleph/Discovery/Cogops
elan run leanprover/lean4:v4.35.0 lean -o /tmp/cogops_build/Aleph/Discovery/Cogops/PricedRefinement.olean PricedRefinement.lean
LEAN_PATH=/tmp/cogops_build elan run leanprover/lean4:v4.35.0 lean HandoffRetention.lean
python3 controls_refine_or_create.py     # Python 3.12.3
python3 controls_priced_refinement.py
python3 controls_handoff_retention.py
elan run leanprover/lean4:v4.35.0 lean WarrantMandate.lean
python3 controls_warrant_mandate.py
elan run leanprover/lean4:v4.35.0 lean StoppingDisclosure.lean
elan run leanprover/lean4:v4.33.0 lean StoppingDisclosure.lean
python3 controls_stopping_disclosure.py
elan run leanprover/lean4:v4.35.0 lean Darkening.lean
elan run leanprover/lean4:v4.33.0 lean Darkening.lean
python3 controls_darkening.py
elan run leanprover/lean4:v4.35.0 lean LpBell.lean
elan run leanprover/lean4:v4.33.0 lean LpBell.lean
python3 controls_lp_bell.py
elan run leanprover/lean4:v4.35.0 lean CarrierTransport.lean
elan run leanprover/lean4:v4.33.0 lean CarrierTransport.lean
python3 controls_carrier_transport.py
```

## Fences (read before citing)

- Manuscript numbers are supplied unless a row says recomputed /
  kernel-checked. Manuscript Lean/Python/Rust estates were not
  rerun; subdirectories (`code/`, `lean4/`, `sources/`, receipts)
  are listing-only unless a row says fetched. Partial-depth rows:
  120–150, 160–220, unnumbered principal texts; 247 plan only;
  160/180 one release/example each.
- 248 provenance is blob-SHA verified, not size-matched: manuscript
  `d46a210e605e1e8624573a7164555e3840cc614e`, `finite_witness.py`
  `3a7cbd227823adcddcc5e0772c84fdd626d3a4de`, both at base
  `cf80c893`; local copy hashes to the manuscript blob and the
  manuscript was fetched via GitHub in piece 2.
- Integration: isolated `lake build` of the three Cogops files
  PASS (4.35.0); standalone compile also PASS under repo-pinned
  4.33.0. Canonical estate build NOT established: Cogops is not
  wired into `Aleph.lean`/lakefile roots (promotion step), and
  the full estate was not built. Restated shapes fenced.
  `LggrVIII` statements names-only. Criterion order lives outside
  Aleph proper (ANA-005 `Muse003Criterion.lean`), placement open.
- Bounded claims: adequacy dichotomy does not establish either
  move available/admissible/affordable; priced results are relative
  to admitted cost functionals + comparison classes; price,
  admissibility, codebook, mandate are per-instance Terms.
- CI: import boundary PASS, Vercel PASS; fast gate/web/dev CI FAIL
  on missing/moved paths already absent at base `cf80c893`
  (evidence in `VERIFICATION.md`). Repo-wide CI not fixed here.

## Queue summary

Next: carrier/transport; depth repair incl.
`TeachingInterface`; promotion pass (Jeremy's call). Full order
in `PLACEMENT_MAP.md`.

## Piece 9 (depth repair + fourth-review remediation, final pre-promotion)

Depth repair: 209 serialized fetches at base `cf80c893`, no 429.
67 partial rows examined: **upgraded 31, corrected 7, fenced 35**.
COG-009 verifier fetched/corrected (009->100, 010->110; archived
axiom-name check only; not run), relationship unverified-lead ->
discovery-local. Unverified-lead now 3 (COG-060/076/081, fenced
with reasons). Corrections: 120 editions/0.2 second edition; 150
no DAG file; 160 all 7 Bell releases, census supplied, v0.7.1
Thm8 correction; 180 broader than RSI example (T_glue withdrawn,
native-gateway 3687/3 not full pass); 210 first_draft is a
different reading; COG-032 stale fence. Large/binary listing-only
sized in VERIFICATION.

Owners: `LggrVIII` fully recovered (199 decls, blob 2cc19f21;
107/142 fixture tail, names not owners; optional stopping =
2-step fair-tree conservation only, no martingale/regret).
`TeachingInterface` recovered (19 decls); does not own 228
span/rank. Criterion order owned in Aleph proper:
`Aleph.Relation.CriterionRefines/infCriterion/supCriterion`;
`CriterionLE` stays ANA-005; G5 closed as absence.
227/232 writer-communication: classified, **no build** —
necessity owned by profile counting, non-definitional parts need
docket/hold-vs-write semantics absent from stage; fetch 227
definitions before building.

Fourth review (head 290a8165) remediation, all findings verified,
none refuted: R4-01 LP checkers fail-closed (dimensions, senses
incl. correct `<=`, exact int/Fraction types; review example
rejected; 9000-call malformed fuzz, 0 exceptions). R4-02
structured `Presentation`/`Iso`/`Rigid`, `structured_iso_unique`
+ exists form; Fin3 order + directed path rigid, directed cycle
non-rigid, (Z,S) non-rigid, (Z,S,0) rigid (finite analogues
labelled + infinite Int proved). R4-03 image op-preservation
antecedent explicit. R4-04 `checkCert_refuses_gap` generalized
c.x != b.y. R4-05 candidate-map enumeration replaces kerLE
sanity. P3 Fin2/Fin3 docs fixed. All 8 modules compile pinned
4.33.0 and 4.35.0 (16/16); pieces 5-6 axiom footprints gain
Classical.choice on 4.35.0 (pre-existing, fenced).

**Piece-9 totals: 237 theorems, 339,156 controls,
ledger 152 rows/14 cols/0 malformed.** Promotion pass done
(see top); merge Jeremy's call. Review
recommendation noted: close Discovery PR before further modules;
next canonical ownership/integration, merge Jeremy's.
