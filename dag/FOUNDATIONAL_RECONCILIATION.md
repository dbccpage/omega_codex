# One–Aleph–WDP reconciliation ledger

## Scope and current status (2026-12-24, PR #1584)

Objective: absorb ANA-004-WDP into ANA-000-ONE-ALEPH, canonical
declarations in `fm/lean/Aleph`, conditional extensions explicit, unique
derivations retained. CODA is historically earlier, mathematically
downstream. Merge order: #1584 before #1593; dag/ledger edits here are
scoped so the #1593 deterministic re-run can follow. Merge is Jeremy's.

Branch reconciled with main `912860b38` (merge `1876680d2`); TFQM
section relocated to `atlas/ANA-300-TFQM` as TFQM-87. Compilation
executed: Lean v4.35.0 pinned, Lean core + local Aleph modules (no
Mathlib), exit 0 for FiniteControlDescent (31 axiom audits, no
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
  enumeration explicit), `strict_refinement_may_remain_unsound`.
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
