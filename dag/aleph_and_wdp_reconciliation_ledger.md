# One–Aleph–WDP reconciliation ledger

## 2026-12-25 Consolidation Update (`consolidate/foundational-mathematics`)

The foundational nucleus across `atlas/ANA-000-ONE-ALEPH`, `experiments/006_below_above_outside_lean`, and `atlas/ANA-004-WDP` is now consolidated into `atlas/ANA-000-ONE-ALEPH/` with shared library ownership in `fm/lean/`. See:

- `atlas/ANA-000-ONE-ALEPH/FOUNDATIONAL_DAG.md` (verified acyclic dependency DAG, `v4.35.0`)
- `atlas/ANA-000-ONE-ALEPH/MIGRATION_LEDGER.md` (exact source-to-destination disposition & retention ledger)
- `atlas/ANA-000-ONE-ALEPH/OPERADS_AND_ANTIBODIES.md` (12 candidate operations, 16 consolidated antibodies)
- `atlas/ANA-000-ONE-ALEPH/paper_claim_ledger.md` Part XII (69 new zero-`Classical.choice` theorems in `One/000`–`030` + 7 zero-Mathlib WDP modules migrated to `fm/lean/Math/WitnessedDifference/` + 2 `AlephIR` duplicates retired).

## Scope and current status (2026-12-24, PR #1584)

Objective: absorb ANA-004-WDP into ANA-000-ONE-ALEPH, canonical
declarations in `fm/lean/Aleph`, conditional extensions explicit, unique
derivations retained. CODA is historically earlier, mathematically
downstream. Merge order: #1584 before #1593; dag/ledger edits here are
scoped so the #1593 deterministic re-run can follow. Merge is Jeremy's.

Branch reconciled with main `912860b38` (merge `1876680d2`); TFQM
section relocated to `atlas/ANA-300-TFQM` as TFQM-87. Compilation
executed: Lean v4.35.0 pinned, Lean core + local Aleph modules (no
Mathlib), exit 0 for FiniteControlDescent (40 axiom audits (every public theorem), no
`sorryAx`; `canDecodeAll_iff_sound` uses `Classical.choice`, all other
audited public theorems choice-free ⊆ {propext, Quot.sound}),
canonical MinusOne, FiberDescent, Obstruction bridge, fm WDP owners,
and rewired importers ComplexGrowth/QuantumImports/WdpBatch2/
Boundaries/Symmetry/FiniteDistinctionAxiomReport. PacketAdapter not
compiled: its EmpiricalModel dependency imports Mathlib (pre-existing).

## Implemented bridges in #1584

- `Aleph.Obstruction.kernelO_iff_obstructionO` (moved from
  FiniteControlDescent, which no longer imports MinusOne).
- `canDecodeAllFiber_iff_sound`, `stableLiftKernel` (+ maximality,
  strictness), `searchDistinction_none_iff_eqUpTo` (exhaustive
  enumeration explicit), `strict_lift_exists_for_unsound_report`.
- MinusOne unique content migrated to canonical `Aleph.MinusOne`
  (scope system with exclusive-verdict obstruction, bipartite escape,
  Lawvere/projection separation, magmoidal diagonal, Ker/Im/ReportEq,
  coupled kernels); paper-local MinusOne deleted.
- Descent/retraction absorbed into `Aleph.Discovery.FiberDescent`
  (surjective descent, section factorization, factor uniqueness,
  retraction defect, `ir_idempotent`); `One/8.0.WitnessedDifference`
  deleted (24 declarations: 10 exact duplicates of
  `1.1.0.0.11.Difference`, Descent block migrated/equivalent).
- WDP Core/Difference/Descent/Obstruction/Observer/Measurement/
  FiniteDistinction/BehavioralQuotient deleted as exact duplicates of
  fm owners (128-declaration census for the first six: 96
  EXACT_DUPLICATE, 5 PROVED_EQUIVALENT, 27 UNIQUE_PROVED in Core —
  all present verbatim in `fm/lean/Math/Imported/WitnessedDifference`
  Core); importers rewired, no shims. WDP tree builds now require
  LEAN_PATH including `fm/lean` and
  `fm/lean/Math/Imported/WitnessedDifference` for
  `WitnessedDifference.Core` importers.

## Canonical ownership and adjudicated decisions

F01 import independence ≠ mathematical independence; MinusOne
exclusive-verdict obstruction is canonical (raw paper form weaker).
F02 Relation.Witnessed is CONDITIONAL representation, not derivation.
F03 KernelO/O same body, bridge now in Obstruction. F04 realized-
quotient choice-free descent reused; subtype interface distinct.
F05 static adequacy ≠ transition-stable refinement. F06
`finite_refinement_bound` ≠ extractor; `extractSep_*` owner is
One/1.5.FaithfulNormalization. F07 MinusOne paper-only inventory
completed (82 names; unique migrated, duplicates not copied).
F08 8.0/8.1 audited before absorption. F09 criterion/teaching/
reconstruction owners inspected, not recreated. F10 functional
factorization ≠ cohomological exactness; constant demand factors
regardless. F11 unconstrained reflection withdrawn, conditional open.

01C corrections preserved: quotient-to-realized-image inverse does not
imply a section into S (section sufficient, necessity unsupported;
proposed iff rejected); dynamic closure refines liftKernel weakly,
strictness by counterexample only; dependent outputs need dependent
product encoding; decidable equality sufficient not necessary for
Boolean verdicts; Init-only imports ≠ empty axiom footprint; four
source tails read (MinusOne, ConstructiveSynthesis,
FaithfulNormalization, GenerativeReconstruction declaration censuses).

02B–02D: WITHDRAWN parallel FiberDescent and IntCochain2/
WitnessedCochain interfaces; total vs realized-quotient decoding
distinct. CONDITIONAL discrete ℓ¹ (already formalized in Aleph gauge
modules) and real ℓ¹ (OPEN FOR FORMALIZATION, external layer; neither
from primitive difference alone). HELD items resolved where census
allowed: WD2 owners are fm FiniteDistinction/BehavioralQuotient;
literal H+3 countdown not found (m−2 WD2 vs m−1 One countdown).
PrimitiveDifference/parity owner is `1.1.0.0.11.Difference`, not
`0.0.2.1.0.PrimitiveDifference`; parity is admitted readout.
`l1Mass`/`closureMass`/`CochainComplex2`/`int_triangle_d1_d0` do not
exist; mass/closure content is in Obstruction (`triL1`,
`triResidualMass`); raw exact-cochain mass ≠ quotient residual mass.
No bare WDP-001/WDP-005…009 IDs; historical IDs are GEN-WDP-01…75
and WD2-L1/T1…T6, preserved unrenumbered.

Foundational distinctions: host Type is not a physical ambient
container; control lists are not global time; choice-free ≠ zero-axiom;
bare obstruction does not determine repair; static refinement, dynamic
closure, reconstructive Lift are separate; supplied total action ≠
refusal-preserving partial action; necessity is not inferred from
compatibility. Host/authority: no checker, no verified status.

## Open obligations and deletion gates

UNREVIEWED, retained: remaining ANA-004-WDP tree (17,685-line
manuscript, code, ~120 other Lean modules), DAG derivations
01_pregenesis (334 files), 02_genesis (120), 02_genesis_original_open
(11), 03_finite_obstruction (263), 04_authorization (15),
05_mssn_sn (38), 06_wdp (642), 07_l1_emergence (13) — not migrated or
deleted in this PR; `dag/claim_ledger.md`,
`dag/lean_receipt_relocations.json`, `dag/FILE_RECEIPTS.tsv` do not
exist at `dag/` (they live under `dag/derivations/`). Atlas-wide claim
ledger/map not updated (scoped for #1593 re-run). Real ℓ¹ OPEN FOR
FORMALIZATION. n−m counting bound paper-level/Open. Z3/patch named
exactness variants in deleted paper MinusOne were near-duplicates of
GenerativeReconstruction with small statement losses (IsExactZ3,
exact⇒closed named forms, omegaExact nonzero conjunct) — recorded
here, not migrated. Tier0/Tier1 and IrreflHit/Coherent separations
remain unstated. General PrimitiveProjectionObstruction ↔ KernelO
bridge absent (Bool bit bridge only). Delete only after verified
equivalence/subsumption and client migration; unreviewed/uncompiled
is not false.

## Execution receipt (regenerated at delivery head)

- Final head: see PR #1584 (this file's commit is the last content
  commit; receipt counts below are vs main `912860b38` before it).
- Reconciliation: merge `1876680d2`, 0 behind main at merge; TFQM
  relocated, ledger preserved, obsolete atlas paths not resurrected.
- Commits created on branch after `84948758`: 20 (incl. merge).
- Files vs main: 28 changed before this ledger rewrite,
  +1,389 / −3,642 lines.
- Deleted (10): One/0.0.MinusOne (1,046), One/8.0.WitnessedDifference
  (271), WDP Core (160), Difference (55), Descent (200), Obstruction
  (482), Observer (157), Measurement (108), FiniteDistinction (764),
  BehavioralQuotient (358).
- Duplicate declarations eliminated: WDP six-module census 96 exact +
  5 equivalent; 8.0 24; paper MinusOne 47 common + duplicate groups;
  WD2 modules verbatim/superset in fm.
- Unique migrated: MinusOne scope/bipartite/missing-image/magmoidal/
  Ker-Im/coupled → `Aleph.MinusOne`; Descent/retraction →
  `Aleph.Discovery.FiberDescent`; kernelO bridge → `Aleph.Obstruction`.
- Claim/DAG IDs relocated: TFQM-87 added; GEN-WDP/WD2 correspondence
  recorded in ANA-000 ledger; no IDs renumbered; DAG derivations
  untouched (outstanding above).
- Compilation/axioms: as in Scope section; inventory generated
  locally (45,251 declarations across fm/lean/Aleph, ANA-000 lean4,
  ANA-004 lean4).

## Declaration-level migration receipt (finalize pass, 2026-12-24)

Classification: identical = same statement/body modulo header/import/
namespace/formatting; generalized = canonical statement strictly
stronger or universe-polymorphic form; replaced = equivalent by
unfolding/iff in different form; retired = no surviving declaration,
justification stated. Census method: line-initial declaration
extraction plus statement-level comparison against canonical owners;
counts below are that census, not elaborated-environment enumeration.

| Deleted file | Decls | Canonical survivor | Class |
| --- | ---: | --- | --- |
| One/0.0.MinusOne | 129 | `Aleph.MinusOne` (67 pre-existing + migrated unique groups: scope/bipartite/missing-image/magmoidal/Ker–Im/coupled) | 47 identical/common; unique groups migrated (generalized where universe-polymorphic); retired: Z3/patch named-exactness variants (IsExactZ3, exact⇒closed named forms, omegaExact nonzero conjunct) — near-duplicates of GenerativeReconstruction with small statement losses, recorded in Open obligations, not migrated |
| One/8.0.WitnessedDifference | 24 | `Aleph.«1.1.0.0.11.Difference»`; Descent/retraction in `Aleph.Discovery.FiberDescent` | 10 identical (Difference block); Descent block replaced/migrated; no retired unique |
| WDP Core | 29 | `fm/lean/Math/Imported/WitnessedDifference/WitnessedDifference/Core.lean` (verbatim + import header; diff = 8 header lines) | identical (27 UNIQUE_PROVED vs fm/Aleph+One are present verbatim in the Imported owner) |
| WDP Difference | 8 | `Aleph.«1.1.0.0.11.Difference»` | identical (part of 96) |
| WDP Descent | 13 | `fm/lean/Math/WitnessedDifference/Descent.lean`; retraction content `Aleph.Discovery.FiberDescent` | identical/replaced (part of 96/5) |
| WDP Obstruction | 50 | `Aleph.«1.1.2.0.0.Obstruction»`; `fm/lean/Math/WitnessedDifference/Obstruction.lean` | identical (part of 96) |
| WDP Observer | 22 | `Aleph.«1.1.0.0.120.Observer»` (superset: +5 declarations) | identical, canonical generalized by addition |
| WDP Measurement | 6 | `Aleph.«1.1.0.0.117.Measurement»` | identical |
| WDP FiniteDistinction | 51 | `Aleph.«1.1.0.0.198.FiniteDistinction»` (55 decls, superset) | identical/generalized |
| WDP BehavioralQuotient | 27 | `Aleph.«1.1.0.0.204.BehavioralQuotient»` (27 decls) | identical |

WDP six-module census total: 128 = 96 identical + 5 replaced
(PROVED_EQUIVALENT) + 27 unique-proved present verbatim in the
Imported Core owner. No unique declaration is unaccounted; the only
retired items are the MinusOne Z3/patch variants above.

## Finalize-pass build/binding receipt (2026-12-24)

- Root `lakefile.toml`: the `WitnessedDifference` lean_lib
  (srcDir `lean4`, 547 roots) resolved 0/547 at base main
  `912860b38` as well as at head — `lean4/` does not exist at repo
  root; it was not a working target before this PR's deletions.
  Removed with its `defaultTargets` entry. Canonical targeted libs
  remain: `AnomalonCosmosMathWD` (srcDir `fm/lean/Math`, 46/46 roots
  resolve, incl. `WitnessedDifference.Descent`) and
  `AnomalonCosmosMathWDCore` (srcDir
  `fm/lean/Math/Imported/WitnessedDifference`, 1/1,
  `WitnessedDifference.Core`). `EschatonLocalPorts` repaired from
  srcDir `lean4`/`WitnessedDifference.EdgeWithoutNodes` (unresolvable)
  to srcDir `fm/lean`/`Aleph.«1.2.0.0.18.EdgeWithoutNodes»`.
  fm WD modules outside the 46 roots are untargeted, as they
  effectively were under the unresolvable lib.
- Import binding: 30 direct importers of
  `WitnessedDifference.{Core,Descent,Obstruction,BehavioralQuotient}`
  in fm/lean (15 Aleph, 15 Math). Core binds to the Imported owner,
  Descent/Obstruction to `fm/lean/Math/WitnessedDifference/` — already
  canonical, not the deleted ANA-004 duplicates. One exception
  rewired: `Computation.SeparatedWordsStateBound` imported
  `WitnessedDifference.BehavioralQuotient`, which has no
  `fm/lean/Math` owner; now imports
  `Aleph.«1.1.0.0.204.BehavioralQuotient»` (same namespace). No shims.
- Reverse-dependency compile (Lean v4.35.0 pinned, multi-root
  LEAN_PATH fm/lean + fm/lean/Math + Imported + Derivations/Studies):
  29/30 direct importers compile exit 0 with their closures.
  Sole failure `WitnessedDifference.Probability`: unchanged vs base,
  contains `sorry` and type errors (`sumUniv … : ℚ` expected `Int`)
  under the verbatim-identical Core; pre-existing, fenced, not fixed
  here. Aggregate lake build and CI not run.
- FiniteControlDescent: `eqUpTo_equivalence` moved into
  `section BoundedEquivalence`; `strict_refinement_may_remain_unsound`
  renamed `strict_lift_exists_for_unsound_report` (original report
  unsound; no intermediate refined report exhibited — none exists in
  the sandwich fixture, whose lifted kernel is discrete);
  `liftKernel_idempotent`/`repair_exact`/`liftKernel_no_obstruction`
  demoted to propositional wrappers on all surfaces. Axiom audit
  expanded to all 40 public theorems: exit 0, no `sorryAx`, only
  `canDecodeAll_iff_sound` depends on `Classical.choice`, rest
  ⊆ {propext, Quot.sound}. Constructive search unchanged.
- Python: `test_dv_r08_coda_consolidation_lean_targets_verified`
  fixed (stale `atlas/papers/000_anomalon_cosmos/` prefix and deleted
  8.0 target; now asserts 8.0 absent, canonical Imported Core
  present/sorry-free, 8.1 target intact) — 1 test OK.
- `dag/evidence_relocation.md` + inventory: old
  `lean4/WitnessedDifference/…` paths are historical relocation
  locators, retained verbatim; no active reference to any of the 10
  deleted files was found there. Historical evidence not rewritten.
- OPEN unchanged: n−m counting bound, real ℓ¹, TOE/physical claims.
