# Synthesis redundancy audit — PR #1531, Slice C

AuthorityEffect: None. GenesisEffect: None. **Audit only: no deletions, no
Lean edits, not pushed.** Merge, deletion, and retirement remain Jeremy's.

Scope: `0.4.1.13.11.CoveringHigherSynthesis`,
`0.4.2.11.0.ObserverDynamicsSeparation`,
`0.2.3.1.8.FiberDescentClassifier`, as staged in
`~/workspace/po_aleph_repair/stage` at audit time, plus a crosswalk
integrity spot audit. This complements `REPAIR_CENSUS_1531.md`; where the
staged sources have moved since that census, this document supersedes its
counts for these three modules and says so.

## 0. Inputs, provenance fences, drift from prior pins

| Module | Lines | sha256 (prefix) | Decls | Census pin |
|---|---:|---|---:|---|
| FiberDescentClassifier | 1086 | `50464aac5c9d` | 68 (63 thm / 5 def) | 953 lines, 65 decls — **drifted** |
| CoveringHigherSynthesis | 490 | `b6966aa36122` | 24 (24 thm / 0 def) | 490 lines — matches census hash |
| ObserverDynamicsSeparation | 638 | `7ab8a30bbbcd` | 57 (47 thm / 9 def / 1 structure) | 464 lines, 47 decls — **drifted** |

Drift is repair work already in the stage, not an error in either count:
Classifier gained the §7 cost fence (3 theorems,
`joint_coarsest_cost_minimal_of_monotone_cost`,
`joint_coarsest_not_cost_minimal_countermodel`,
`joint_coarsest_realized_alphabet_exceeds_report`); Observer gained an
import of the Classifier and a 10-theorem bridge section (it is no longer
import-free, contrary to census §2). Consequently the census axiom-manifest
arithmetic (93 → 137 PR-introduced theorems) is **stale again**: the three
modules now carry 63 + 24 + 47 = **134 theorems** (was 121), before gauge
appends. Any manifest/receipt must be regenerated from final staged
sources, per census §4 step 2 — not patched from 137.

Method: line-anchored declaration census + proof-shape classification
(anonymous-constructor / direct term application / `Iff.rfl` / `decide` /
tactic), exact normalized-statement duplicate scan across the three
modules, short-name collision scan across the three modules and against
every module in the local mirror
(`po_aleph_complete/work_a/build_tree`), and scripted crosswalk checks
(§5). No build was run; nothing here is kernel or aggregate evidence.
Owner bodies were consulted only in the stale mirror, so owner-overlap
findings are mirror-relative and must be re-run at exact head.

Classification used below, per theorem:

- **A — genuinely new**: new statement whose proof content exists in no
  owner and no earlier declaration in the set.
- **B — derived / fence / countermodel**: new statement, short proof from
  owners or earlier declarations; includes finite fixtures. B-content can
  still duplicate another module's B-content in a different form (marked).
- **C — repackaged**: conjunction package of cited terms, direct owner
  application (`.symm`, `.1`, transitivity), substitution instance
  (e.g. at `D ∘ T`), or `Iff.rfl` between definitionally equal predicates.
  C is not worthless — naming a package is a citable surface — but it is
  not new mathematics and must not be counted as such.

## 1. Counts

| Module | Thm | A | B | C | Conjunction-headed |
|---|---:|---:|---:|---:|---:|
| Classifier | 63 | 6 | 35 | 22 | — (packages named in §2) |
| CoveringHigher | 24 | 1 | 5 | 18 | 20 / 24 |
| Observer | 47 | 0 | 33 | 14 | — |
| **Total** | **134** | **7** | **73** | **54** | |

40% of the theorems in the three synthesis modules are repackaging by
proof shape. That is the headline redundancy number; §2–§4 itemize it.
Zero `sorry`/`admit`/`axiom` declarations (grep). `#print axioms` surface
is inconsistent: Classifier prints all 63 theorems, CoveringHigher 5/24
(only the Slice B restricted-search block), Observer 20/47 (Slice B +
bridge). Stray `#print axioms` in canonical modules should be removed or
completed uniformly before push — currently neither.

## 2. CoveringHigherSynthesis (24 thm, 0 def): a conjunction surface

This module defines nothing. Of its first 19 theorems, **18 are C**:
14 are anonymous-constructor conjunctions of named owner theorems
(`pairwise_agree_glues`, `finite_support_defect_criterion`,
`pairwise_satisfiable_not_joint`, `cycle_family_local_green_global_red`,
`bell_local_green_global_red`, `payload_green_curvature_red`,
`flatness_is_the_triple_condition`, `cech_cocycle_without_generic_h2`,
`holonomy_exactness`, `hollow_vs_filled_triangle`,
`coefficient_dependence_of_exactness`,
`context_graph_boundary_exactness`, `complementary_projection_dynamics`,
`product_projector_dynamics`), and 4 are direct owner applications or
projections (`cap_search_none_is_family_exact` =
`capSearch_none_iff`; `retraction_defect_separation` =
owner theorem verbatim; `graded_square_fence` = `.1` of
`graded_square_commuting`; `zero_residual_is_not_demand_fidelity` =
anonymous pair of two `ResidualDistance` theorems). The sole B is
`noncommuting_idempotents`, a `decide` fixture on `Mat2` not found in the
mirror copy of its owner `0.4.1.13.1.HigherCellOnset` (mirror-relative).

20/24 statements are conjunction-headed. The conjunctions are honestly
fenced in doc comments (each clause's owner is named), so this is
packaging, not misattribution — but the 19 crosswalk PROMOTED rows
`W3-*` (§5) promote *packages*, and a reader counting PROMOTED rows as
new results overcounts new mathematics by 18/19 in this module. The
genuinely new content is the Slice B restricted-search block:
`restricted_search_none_of_representatives` (A) plus 4 B fences
(countermodel, strict-weakness, outside-family, permutation invariance) —
and those 5 are precisely the theorems with **no crosswalk row** (§5).

Import note: imports `0.4.1.13.0–13.9`, not `13.10.CochainBoundary`
(census §2, unchanged). No declaration references `13.10`.

Disposition: **keep as a named synthesis surface; re-label, don't
delete.** Deleting C-packages would break 19 PROMOTED crosswalk rows and
every citation of the package names, for zero mathematical gain. The
correct repair is accounting: PR-body / census language must say
"19 packages over 10 owners + 5 restricted-search theorems", not
"19 promoted theorems" unqualified.

## 3. ObserverDynamicsSeparation (47 thm): fixtures + triple representation

Three layers, now stacked in one file:

1. **Fixtures (27 thm, B23 / C4).** Eight are one-line applications of
   `no_decoder_of_collision` to concrete collisions; the rest are
   `decide`/short-tactic separations. This is the module's real content
   (required-structure ladder, leakage, budget, replay, authority) and
   is genuinely B: new finite statements, trivial proofs. C items:
   `no_decoder_of_collision` itself (already owned — see below),
   `axisProj_idempotent` (`rfl`), `checked_certificate_rejects_violation`
   and `checked_certificate_accepts_valid` (both `rfl`).
   `sqNorm_sign_blind` has a statement **exactly identical** to
   `sqNorm_not_vector_demand` (only the witness pair differs) — the
   only exact statement duplicate in the three modules (normalized scan;
   def-signature coincidences excluded). Both names are
   crosswalk-referenced from different rows (`sqNorm_not_vector_demand`
   in atlas 050 A1, `sqNorm_sign_blind` in W4-SEP-STRUCT), so deleting
   either is **not** trivially safe without a same-commit row edit.
   Title fence (census §5, still open): `leakage_grows_report_constant`
   proves only the closed form `(0, n)`; neither growth nor report
   constancy is a stated conjunct. `quadratic_plus_linear_separates`
   proves only `≠` of two values, no decoder.
2. **Slice B plain-form dynamics (10 thm, B10).** General
   dynamical-adequacy criterion, restricted-decoder coverage, and
   countermodels — proved in plain decoder/fiber form. Every one
   duplicates Classifier §6/§8 content in another vocabulary
   (`dyn_adequate_iff_no_collision` ≈ `dyn_no_obstruction_iff`;
   `dyn_not_static` ≈ `dyn_not_static_countermodel`;
   `dyn_empty_no_ambient_decoder` ≈ `dyn_empty_ambient_boundary`;
   `dyn_decoder_not_unique_int` ≈ `dyn_nonsurjective_decoder_not_unique`;
   `restricted_decoder_not_universal` ≈ restricted-search fences).
3. **Bridge (10 thm, C10).** Added in repair: imports the Classifier and
   restates layer 2 in `KernelLe p d` vs `KernelLe p (d ∘ T)` form.
   9 are direct applications of named Classifier theorems, 1 is
   `Iff.rfl` (`static_adequate_iff_kernelLe`). The section honestly
   marks itself as duplication. It is a translation surface, not new
   content — but it makes the triple representation explicit:
   plain form (layer 2) + Classifier original + bridge restatement,
   for the same separations, all retained.

Duplicate ownership beyond the set: `no_decoder_of_collision` already
exists, with the same statement up to argument order, in three mirror
modules — `0.2.4.0.16.ReportCollision`
(`OmegaCodexEschaton.ReportCollision`), `0.2.5.0.10.PartialObservation`
and `0.2.5.0.8.FourStartingPoints` (`Eschaton.PartialObservation`) —
mirror-relative, namespaces distinct so no kernel collision, but this is
the fourth owner of one lemma. The Classifier's `O`-vocabulary
(`O_blocks_factors`, `mistake_iff_O`) is a fifth form. Consolidation
means importing one owner and deleting plain forms — an owner-visible
change, **not** done here, and not to be papered over with aliases
(no-shims rule).

Defs (9 + 1 structure) are fixture-local and mostly trivial:
`coarseReport` = `Prod.fst`, `refinedReport` = `id`,
`checkDefectBound` wraps `decide (· ≤ ·)`, `axisProj`/`leakage`/
`leakStep`/`projAxis`/`projDiag`/`budgetedReport` are the fixtures'
carriers. None is a parallel framework; none should be cited as one.

Disposition: **keep fixtures; layers 2–3 are the redundancy.** The
bounded repair (Jeremy's call, not this slice): either delete layer 2
plain forms now that the bridge cites the Classifier (keeping fixtures
that the crosswalk names), or delete the bridge and keep plain forms
with a citation comment. Keeping all three representations is the only
option this audit recommends against. No deletion is trivially safe
today: external references to bridge/plain names cannot be excluded
from the staged subset.

## 4. FiberDescentClassifier (63 thm, 5 def): real core, packaged shell

By section (A/B/C):

| § | Content | Thm | A | B | C |
|---|---|---:|---:|---:|---:|
| 1 | Kernel inclusion & three decoders | 7 | 0 | 0 | 7 |
| 2 | `findPartner`/`findObstruction` extraction | 11 | 4 | 6 | 1 |
| 3 | Coarsest admissible refinement | 5 | 0 | 4 | 1 |
| 4 | Selected composition (C09/C10) | 3 | 1 | 1 | 1 |
| 5 | Applied ledger rows C02/C06/C12–C14 | 5 | 0 | 1 | 4 |
| 6 | Dynamical adequacy `KernelLe P (D ∘ T)` | 11 | 0 | 7 | 4 |
| 7 | Joint least-informative + cost fence | 13 | 0 | 11 | 2 |
| 8 | Restricted search / representative coverage | 8 | 1 | 5 | 2 |

- **§1 is pure repackaging.** `KernelLe` is definitionally
  `FiberConstant` and `Refines` (third name for one predicate);
  `kernelLe_iff_fiberConstant`, `kernelLe_iff_refines` are `Iff.rfl`;
  realized/subtype/recoverable are `.symm` of owner theorems;
  `ambient_factors_iff_kernelLe_and_nonempty` is transitivity +
  `and_congr`. `descent_classifier` is a 5-way conjunction whose first
  four components are the preceding four theorems verbatim; only the
  fifth (obstruction-pair iff, classical) is assembled here. It is the
  module's citable headline and simultaneously its largest package —
  crosswalk W1-01 promotes the package.
- **§2 + §4 + §8 carry the A-content**: executable witness extraction
  with soundness/completeness (`findPartner_some/none`,
  `findObstruction_some/none`), C09
  `fiber_law_of_selected_comp_all_inner` (the only PROMOTED atlas row),
  and representative-coverage `kernelLe_of_findObstruction_none_representatives`.
  `mistake_iff_O` is `Iff.rfl` (C). `selectedMap` restates
  `AbsorbResidue.sel`; `AdmissibleRefinement` is a new conjunction
  predicate over owner vocabulary (B-def, legitimate).
- **§5 is applied-by-name**, as its header admits: 4 direct owner
  applications + 1 anonymous conjunction (`quotient_descent_iff_and_unique`)
  + 1 genuine corollary (`surjective_of_unique_descent`).
- **§6**: 4 of 11 are substitution instances of §1 at `D ∘ T`
  (`dyn_kernelLe_iff_fiberConstant` is `Iff.rfl`); the B-content is the
  countermodel suite + `dyn_kernelLe_of_static_of_fiberLaw` +
  iteration. These countermodels are the originals that Observer
  layers 2–3 duplicate (§3).
- **§7**: `joint_least_informative_admissible` and `dyn_joint_coarsest`
  are conjunction/instantiation packages of §3; the rest are real
  fences (forced separations, non-literal-uniqueness, not-globally-least,
  and the repair-added cost fence — monotone-cost transfer + two
  countermodels). Cost fence is B and correctly fenced; it is also
  uncrosswalked (§5).

Disposition: **keep entire.** This module is the canonical owner the
other two should cite; its C-shell (§1, §5, packages) is the price of a
single citable vocabulary and is honestly labelled in-file. The one
naming debt is `KernelLe` as third name — renaming/deleting it now
would churn Observer's bridge and every `dyn_*` statement; record as
accepted alias-by-definition, or fold into `FiberConstant` in a
dedicated rename change. Not this slice.

## 5. Cross-module duplicate clusters (disposition table)

| # | Cluster | Copies | Disposition |
|---|---|---:|---|
| 1 | `KernelLe` / `FiberConstant` / `Refines` / Observer `static_adequate_iff_kernelLe` | 4 names, 1 predicate | Keep; accepted definitional alias, fence in docs |
| 2 | Static ⇏ dynamical | Classifier countermodel, Observer fixture, Observer `static_not_dyn_int`, Observer bridge | Delete one Observer layer (§3), Jeremy's call |
| 3 | Dynamical ⇏ static | Classifier, Observer plain, Observer bridge | Same as #2 |
| 4 | Empty-boundary ambient failure | Classifier, Observer plain, bridge general form | Same as #2 |
| 5 | Nonsurjective decoder non-uniqueness | Classifier (Bool), Observer (Int) | Keep both only if carrier difference is cited; else fold |
| 6 | Representative-coverage restricted search | Classifier §8 (8 thm), Observer (2), CoveringHigher (5) — three schemas, one proof pattern | Keep statements (different predicates: `KernelLe`, decoder, `fits`); name the shared schema in each header; do not claim three independent results |
| 7 | Zero residual ≠ fidelity | CoveringHigher (`ResidualDistance`), Observer (`axisProj`) | Keep; different fixtures, same separation — cross-cite |
| 8 | Noncommuting projections | CoveringHigher (`Mat2` decide), Observer (`Bool × Bool`) | Keep; cross-cite |
| 9 | `no_decoder_of_collision` | Observer + 3 mirror owners + Classifier `O` form | Consolidate to one owner in a dedicated change; no shim |
| 10 | `sqNorm_*` exact duplicate | 2 in Observer | Delete one **with** same-commit crosswalk/snippet row edit; not trivially safe alone |
| 11 | Joint coarsest repair | Classifier §3/§7 (3 forms), Observer bridge `dyn_coarsest_admissible_repair` | Keep Classifier; bridge copy falls with §3 decision |
| 12 | Negative-search fence | Classifier `findObstruction`, CoveringHigher `capSearch` | Keep; different searches, same fence — cross-cite (cluster 6) |
| 13 | `descent_classifier` / `joint_least_informative_admissible` packages vs components | In-module | Keep as citable headlines; count as packages, not results |

Name-level: zero short-name collisions across the three modules; the
only mirror collisions are cluster 9. Exact-statement duplicates:
exactly one pair (cluster 10).

**Deletions performed: 0.** No candidate is trivially safe: every
duplicate name checked is referenced by the crosswalk, a snippet, an
in-file `#print axioms`, or cannot be proven unreferenced from the
staged subset. Preferring audit-only, per assignment.

## 6. Crosswalk integrity spot audit

Recomputed from the staged TSV (1175 rows, 14 columns); counts match
`CROSSWALK_RECONCILIATION_REPAIR.md` exactly: disposition DISCHARGED 308 ·
CONDITIONAL 281 · INVALID 233 · BLOCKED 130 · OPEN 81 ·
EXISTING_OWNER 62 · DUPLICATE 41 · PROMOTED 26 · COUNTERMODEL 13;
verified PROVED 439 · BLOCKED 360 · CHECKED 171 · ASSUMED 109 ·
CONJECTURE 89 · REFUTED 7. Partition 1175 = 217 atlas + 807 Discovery +
151 extra (113 predecessor + 38 owner/new) re-verified. No
PROVED+INVALID/BLOCKED incoherent rows; all 7 REFUTED rows sit in
COUNTERMODEL/INVALID; `(source_path, claim_id)` unique (claim_id alone
collides 32× across families — expected, not a defect). Empty-field
mass is confined to `source_declaration` (173), `missing_hypotheses`
(192), `countermodel` (313); no empty disposition/verified/destination
fields. DUPLICATE 41 identified, **0 eliminated** (unchanged).

Findings:

1. **Checker fails on the staged subset.** Running
   `check_crosswalk_reconciliation.py` against `po_aleph_repair/stage`
   exits 1: `snippet rows checked=229, expected 255`. The 26-row gap is
   exactly the unstaged 020 (19) + 080 (7) snippets; there are **zero**
   status-mismatch failures among the 229 checked. So the staged repair
   is not self-verifying: the checker's hard-coded 255 assumes a full
   tree overlay that the stage does not contain. Either stage the two
   remaining snippets or make the expected count a parameter with the
   staged-subset expectation recorded. Do not cite "checker passes"
   for the stage as-is.
2. **Crosswalk lags the repaired modules.** Declarations named anywhere
   in the TSV: Classifier 15/68, CoveringHigher 19/24, Observer 23/57.
   Unnamed mass is concentrated exactly where repair/Slice B added
   content: all 5 CoveringHigher restricted-search theorems, all 10
   Observer bridge theorems, all 10 Observer Slice B dynamics theorems,
   Classifier §6–§8 almost entire (incl. the 3 cost-fence theorems).
   PROMOTED 26 therefore describes the pre-repair surface: 19 W3 package
   rows + 3 W4 bundled rows (19 fixture names) + W1-01/02/03 + C09.
   The genuinely new A/B content (§1) is largely the unrowed part.
   Repair should add rows or explicitly fence the TSV as
   pre-repair-surface; silently leaving PROMOTED 26 beside 134 theorems
   invites the overcount §2 warns about.
3. **PROMOTED destination check passes** for all 26 rows against staged
   files (script check 2, no failures) — but it is a name-presence
   grep, not statement equivalence. W1-01 promotes the
   `descent_classifier` conjunction package; W3 rows promote
   conjunction packages (§2). Relation remains a claim, per the
   reconciliation doc's own fence.
4. **Unfetched-destination fence holds**: 19 destination-unfetched
   rows, 0 verified-owner claims among them (script check 3, passes).
   The 113 predecessor rows remain BLOCKED/BLOCKED. Unchanged from
   reconciliation §3; spot audit confirms, does not extend.
5. Head-pin staleness noted in reconciliation §4 (`FINAL_CENSUS_C.md`
   PROMOTED 28 etc.) is outside the staged subset and was not
   re-verified here.

## 7. What this audit does not establish

No build, no axiom audit, no exact-head identity, no kernel-environment
census, no statement-equivalence between crosswalk rows and canonical
declarations, and no coverage of owner bodies beyond the stale local
mirror (cluster 9 and the `noncommuting_idempotents` B-rating are
mirror-relative). A/B/C ratings are proof-shape judgments from source,
not kernel facts. Aggregate `lake build Aleph` at exact head remains
BLOCKED (build receipt); nothing here discharges it.

## 8. Recommended bounded next steps (in order)

1. Fix checker self-verification on the stage (finding 6.1) — smallest,
   unblocks every other claim about the TSV.
2. Accounting language: packages vs results (§2, §4) in PR body/census;
   regenerate axiom manifest from final sources (134 thm in these
   modules, not 121/137 arithmetic).
3. Jeremy's call: Observer layer 2 vs layer 3 deletion (§3), and
   `sqNorm` pair deletion with row edit (cluster 10). No shims either way.
4. Crosswalk rows or explicit pre-repair fence for Slice B / bridge /
   cost-fence declarations (finding 6.2).
5. Uniform `#print axioms` policy (complete or remove) across the three
   modules before push.
