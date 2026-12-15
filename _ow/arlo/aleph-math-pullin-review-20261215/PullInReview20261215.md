# Aleph review: pulling fm/lean/Math into the Aleph program; ANA-668 / ANA-666 / ANA-110 status

Date: 2026-12-15. AuthorityEffect: None. No merge authority claimed.
Pinned main at start: `d97c65934daf290738ae4ddc93dacef330dae540`.
**Fence (read first):** GitHub returned HTTP 429 during this run (hard stop);
the three paper manuscripts/ledgers and current-main Math contents were NOT
fetched. Directory listings at the pinned SHA were obtained (below). All
statement-level analysis is on the local 2026-12-13 aggregate
(`discovery_cogops/agg1282`), which is a subset of current main. Nothing here
attributes claims to ANA-668-ALEPH, ANA-666-ONE, or ANA-110; no paper/DAG
status is changed. Re-verify every name against current main before landing.

## 0. Verified at pinned main (listings only, recomputed)
- `fm/lean/Math` exists with that exact case. Top entries seen: `23.lean`,
  `AffineBernstein.lean`, `AlephMathlibBridge/`, `Algebra/`,
  `AlgebraicGeometry/`, `AlgebraicTopology/`, `AlgorithmicThinTrees.lean`,
  `Algorithms/`, `AlmostOrthogonality.lean`, `Analysis.lean` (151 B).
  Listing truncated: total Math file count at main is UNCHECKED, and it is
  plainly much larger than the local 67-file subset.
- `fm/lean/` also has `Aleph.lean` (27,532 B), `Derivations/`, `External/`,
  `NormalForms/`, `ProofChecks/`, `Sciences/`, `SourceTaxonomy.md/.tsv`.
- ANA-668-ALEPH: `docs/`, `paper.md` 36,447 B, `paper_change_log.md`,
  `paper_claim_ledger.md` 4,856 B. ANA-666-ONE: `README.md`, `code/`,
  `docs/`, `lean4/`, `paper.md` 27,621 B, `paper_claim_ledger.md` 10,377 B.
  ANA-110-CODA-PRIM-AXIOMATICS: `README.md` 6,318 B, `SHA256SUMS`, `code/`,
  `docs/`, `jupyter_notebooks/`, licenses. Contents unfetched.

## 1. Headline findings (local estate, recomputed; see A_inventory.md)
1. Local Math is Mathlib-free: 0 `import Mathlib` in Aleph or Math,
   lakefile zero `[[require]]`, manifest packages `[]`. Pull-in route for
   local Math = direct move/rename or duplicate retirement, NOT
   re-derivation, NOT bridge. Current main has `Math/AlephMathlibBridge/`
   (name only) — if main Math now imports Mathlib, that part's route flips
   to external-bridge/re-derivation; Aleph must never import Mathlib
   directly or transitively. This is the first thing to re-check on fetch.
2. Boundary already porous: Aleph imports 47 distinct Math-owned modules
   (61 occ, 51 files); `Aleph.lean` closure = 740 files incl. all 67 local
   Math files, plus Sciences/Derivations/Archive/ProofChecks/
   AnomalonCosmos leaks and one `GenesisAtlas.*` import resolved outside
   `fm/lean`. Pull-in is ownership consolidation, not content access.
3. Census: Aleph 651 files / 21,293 named decls (12,787 theorems);
   Math 67 files / 3,033 decls. Forbidden tokens (stripped): sorry,
   axiom, native_decide, Float, sorryAx all 0 in both; 31 `admit` hits are
   the `Ev.admit` constructor, not the tactic.
4. `Aleph.lean`: 434 imports, transitive coverage 650/651 (unreachable:
   `1.1.0.0.35.GenesisConstruction`). `Aleph` lake target exists but is not
   in defaultTargets; 643/871 lakefile roots missing locally (subset).
5. Duplicate owners: Math RelativeCompression/StageRefinement/ObserverPairs
   already rfl-bridged by Aleph *Compat modules (retire/repoint, do not
   pull in); AuthorizationBoundary and imported PrimitiveDifference
   duplicate Aleph owners near-verbatim; `1.2.0.0.9.PrimitiveCats`
   redefines PtdRel/Hom/Initial field-identically to PointedRelations with
   no bridge; IsApart and DiffObs also multiply owned. 0 exact FQ
   collisions; 333 raw name collisions are leads, ~320 not statement-compared.

## 2. Improvements/extensions recommended for fm/lean/Aleph
- Make the `Aleph` aggregate a default/CI target and add an import-boundary
  gate: fail if Aleph.* imports Mathlib, or (policy call, Jeremy's) any
  non-Aleph/non-core module; decide whether toolchain `Std` counts as core
  (13 occ) or Init-only is required.
- Wire the one unreachable module in or banner it with a deletion list.
- Retire bridged Math duplicates via the FiniteHermitianization shim pattern
  (182 B shim into Aleph) instead of maintaining parallel owners.
- Every migration slice lands with: owner statement, rfl/Iff bridge or
  counterexample, #print axioms audit reconciled to census, positive-
  detection control, exact test command, rollback = revert slice PR.

## 3. Prioritized migration roadmap (slices; owner/terms/test/rollback)
Test command template per slice (exact tree, pinned toolchain):
`cd fm/lean && lake build Aleph` under leanprover/lean4:v4.33.0, plus
`#print axioms` audit file for the slice; rollback: revert the slice commit.
Refused near-miss per slice: a same-named Math decl whose statement differs
in domain/hypotheses must be bridged or renamed, never silently identified.
- S0 (gate, first): re-fetch current main; classify main Math by
  `import Mathlib` reachability; split roadmap into core-only (move) vs
  Mathlib-tainted (bridge/re-derive). Failing positive case: a Mathlib
  import inside Aleph closure must fail the boundary gate.
- S1 retire bridged duplicates: RelativeCompression, StageRefinement,
  ObserverPairs -> shims/repoint to Aleph owners. Terms: rfl bridges exist.
- S2 Tier-1 pull-ins (no/low deps, 0-few collisions): Computation/Rewriting,
  Algebra/RawFractionArithmetic, InformationTheory/PricedObservation
  (67 KB, no imports, 2 Aleph consumers - highest value), ReportFiberDescent,
  ConstructiveOrderedField, LpCochains, AreaSpectrumLadder, WalkHolonomy,
  ProjectionObstruction leaves. DiagonalFlip done this run (see §4).
- S3 duplicate-owner adjudication (Jeremy's calls): AuthorizationBoundary,
  imported PrimitiveDifference vs ZeroEquivalence.Kernel, PrimitiveCats vs
  PointedRelations, IsApart/DiffObs multiples.
- S4 Tier-2: CechContextCohomology, ChshRepairFloor, ExternalWitness,
  NaturalSectionHolonomy, PathAction, PointingFloor, Recovery;
  split CayleyMengerSchlafli (165 KB) before moving.
- S5 bridge-only until estate deps severed: ClassicalCorner,
  DaggerObserverPairing, DropOneImports, FiniteGravityObstructions,
  SimulationCycleCollapse, OmegaCodex/Presentation, Reasoning/*.
Crosswalk rule: relationship and verification_status are separate fields;
values marked recomputed/supplied/unchecked; compound claims take weakest
evidence class. Full tier table: A_inventory.md §6 (local, fenced).

## 4. Bounded completion work done this run (verified, staged)
- `Aleph/Discovery/DiagonalFlip.lean` (229 lines, 2 defs + 16 theorems):
  general fixed-point-free-flip diagonal (any value type V, Fin c for
  2<=c, sharpness: Unit/Fin 1 onto, identity flip equals a row, empty
  index). Owner-checked: LiftSchedules.cantor_no_surjection is Bool-only;
  bridge corollary derives its exact shape, guarded against owner drift.
  Should join LiftSchedules as its general form. Exact Python control
  exhaustive to 19,683 families + identity-flip positive detection: PASS.
  Mutation control (flipFin:=id) fails compile, as required.
- `Aleph/Discovery/CodaPrimitiveAxiomatics.lean` (182 lines): pointed-
  relation terminal = subsingleton carrier, D2 not terminal, loop not
  initial, no empty carrier, IsApart three-field independence countermodels
  (Unit / Bool-D2 / Fin 3, minimal). Two-initials iso NOT reproved
  (PrimitiveCats owns it). Holds_on: PointedInitiality + PositiveApartness
  signatures only; no continuum/codimension/One claim.
- Joint verification (coordinator): assembled closure of 14 modules
  (both new modules + transitive Aleph deps from agg1282) compiles exit 0
  under BOTH v4.33.0 (pinned) and v4.35.0. Assembled closure, not exact
  tree; full aggregate build NOT run. Axiom audits: DiagonalFlip 18/18
  (9 axiom-free, no Classical.choice/sorryAx); Coda identical both
  toolchains (terminal [Quot.sound] via hom_ext; independence []/[]/[propext]).

## 5. Papers: bounded advance + exact residuals (contents unfetched)
- ANA-668-ALEPH / ANA-666-ONE: NOT completed and not completable this run -
  manuscripts/ledgers unfetched (429). Advance delivered: owner map +
  migration roadmap + two verified Lean residues thematically adjacent
  (diagonal/one-terminal/apartness independence). Residual, exact: fetch
  paper.md + paper_claim_ledger.md (+ ANA-666 lean4/, code/, docs/) at
  current main; atomize open claims; owner-diff each; discharge finite/
  core-checkable, price analytic as Terms (holds_on, domain/codomain/
  regularity, boundary check, not-established); singleton/empty search
  before any bridge. No status change claimed.
- ANA-110-CODA-PRIM-AXIOMATICS: not updated in place (contents unfetched;
  SHA256SUMS present - any edit must regenerate/preserve provenance).
  Advance: statement-level owner map for primitive axiomatics (PrimDiff,
  PrimitiveCore 72-cell matrix, PointedInitiality, apartness family,
  ZeroEquivalence.Kernel; see C_coda_owners.md) + proved independence/
  terminal residue. Single CODA hit locally: doctrine line in
  Math/Imported/CoordinateWiseAdditivity/PrimitiveDifference.lean:31
  (Root W / Root P). Residual: fetch README/docs/code, cross-reference
  axioms to owners above, correction notes preserving history/credits
  verbatim, re-verify at statement level, fence remainder.

## 6. What this does not establish
Anything about current-main Math beyond listings; any paper claim; that
local duplicates/collisions persist at main; aggregate build health;
Mathlib-freedom of main Math. Next run (post-429): S0 fetch/classify,
then paper claim atomization, then push as one PR (AuthorityEffect: None,
no merge), rechecking main head and reconciling staged files first.
