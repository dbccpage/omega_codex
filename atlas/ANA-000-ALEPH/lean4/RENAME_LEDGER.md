# AlephCore Rename & Split Ledger — 2026-12-26

Scope: eradicate the underscore naming scheme (`000_`–`030_`) in
`atlas/ANA-000-ALEPH/lean4/AlephCore/` — the only four files in that directory
not using the dotted numeric address scheme — and bring them into the scheme
used by the other 33 entries. Executed at base `9cd5fc18fdb8cd8fac95825ef97a41dd5368170a`
(main; the touched paths are byte-identical at the reference pin
`6fe70d1f0f6ad7921ada6140d8e5530332a478e5` — the delta for
`atlas/ANA-000-ALEPH/**`, `fm/lean/Aleph/**`, `fm/lean/AlephIR/**` between the
two pins is empty, recomputed with `git diff`).

Method: declaration-level census of the four files (209 declarations,
extracted mechanically) against (a) canonical `fm/lean/Aleph` owners,
(b) `fm/lean/AlephIR`, (c) the dotted `AlephCore` files. Every one of the 209
declarations appears exactly once in the outputs (census: 209 in, 209 out,
no duplicates, none missing). Declaration bodies are byte-identical to the
originals except for the header blocks, namespace lines, and the two
docstring corrections flagged in `CLAIMS_AUDIT.md` (CA-04 is a header
correction; CA-05 is a docstring correction). No declaration was deleted:
the comparison found **no statement-identical duplicate of a canonical
owner** in the four files. The near-duplicates found are divergent variants
(different statements, recorded in `CLAIMS_AUDIT.md` CA-02/CA-03); the
bridges in `0.2` are the only statements linking the `AlephCore.Kernel`
owners to the canonical `Aleph` owners. No shims: the old filenames and old
namespaces are deleted outright, and every importer was rewired
(`lakefile.toml` roots, `AlephCore.lean` imports and `#print axioms` lines).

## Rename / split map

| Old module | New module(s) | Declarations |
|---|---|---|
| `AlephCore.«000_FoundationalEquivalences»` | `AlephCore.«0.2.FoundationalEquivalences»` (namespace unchanged) | 24, all kept |
| `AlephCore.«010_TwoRulesObstructionAlgebra»` | `AlephCore.«0.3.TwoRulesObstructionAlgebra»` (Part 1, namespace unchanged) + `AlephCore.«0.4.RepairMinimality»` (Parts 2–3, new namespace) | 23 + 33 |
| `AlephCore.«020_LiftForgetAndOperadBoundaries»` | `AlephCore.«0.5.LiftForgetUnderdetermination»` (Parts 1–2) + `AlephCore.«0.6.CutLawsAndResiduals»` (Parts 3–5) + `AlephCore.«0.7.OperadAndLocalBounds»` (Parts 6–7), all new namespaces | 32 + 23 + 10 |
| `AlephCore.«030_HostCommitmentsAndBoundary»` | `AlephCore.«0.8.ExecutableObstructionSearch»` (Part 1) + `AlephCore.«0.9.HostBoundaryControls»` (Parts 2–3) + `AlephCore.«0.10.AlignmentObstruction»` (Part 4), all new namespaces | 8 + 19 + 37 |

Addresses `0.2`–`0.10` were free (existing: `0.1`, `1.0`–`1.9`, `2.0`–`2.3`,
`3.0`–`3.4`, `4.0`, `5.4`, `5.5`, `6.0`, `6.1`, `7.0`–`7.4`, `8.1`, `9.0`) and
keep the four foundational modules ahead of the `1.x` layer files, matching
their original `000`–`030` placement.

## Per-group dispositions

### `000` → `0.2.FoundationalEquivalences` — kept whole
- Category A bridges (`one_O_iff_aleph_O`, `one_factors_iff_aleph_factors`,
  `one_joint_eq_aleph_joint`, `fiberConstant_iff_authAdequate`,
  `auth_factorsThrough_implies_one_factors`): **kept**. They link
  `AlephCore.Kernel` (`1.0.Core`) to canonical `Aleph.Obstruction` /
  `Aleph.Refinement` / `AuthorizationIncompleteness` (`fm/lean/Aleph/0.0.0.0.3/4/5`).
  The canonical side's own bridge, `Aleph.Obstruction.kernelO_iff_obstructionO`,
  covers `Aleph.MinusOne.KernelO`, a different pair — no canonical counterpart
  for these statements.
- Category B (`observerToZeroKernel`, `zeroKernelToObserver`, both
  round-trips, `observer_zeroRel_iff_kernel_zeroRel`,
  `decoder_preserves_fibers`, `finite_collapsed_no_decoder`, `unaryGen`,
  `dynamics_future_iff_thetaFam` + 2 private helpers): **kept**. Bridges
  between `AlephCore.Dual.Observer` (`1.0.Core`), canonical
  `OmegaCodex.ZeroEquivalence` (`fm/lean/Aleph/0.0.2.1.1.ZeroEquivalence`),
  `Aleph.Dynamics` (`1.1.Aleph`) and `AlephIR.KernelCongruence`
  (`fm/lean/AlephIR/KernelCongruence.lean`). No canonical counterparts.
- Category C/E separation controls (`empty_source_fiber_constant_not_factors`,
  `directedEdge_not_O`, `irrefl_not_symm_witness`, `directedEdge`,
  `emptyReport`, `emptyAnswer`, `finiteCollapsedReport`,
  `finiteIdentityContinuation`): **kept as divergent variants** of canonical
  `Aleph.Obstruction.empty_source_no_factors` /
  `demand_descends_to_realized_fibers` / `directed_not_obstruction_relation`
  — different carriers (`Empty` vs `Aleph.EmptyCarrier.Presentation`),
  different relation (`directedEdge` vs `Aleph.Relation.directed`), and the
  statements are about `AlephCore.Kernel.O`, not `Aleph.Obstruction.O`.
  See `CLAIMS_AUDIT.md` CA-02/CA-03.
- Header: title corrected (CA-01); the file proves definitional-equivalence
  bridges, it does not remove any duplicate definition.

### `010` → `0.3.TwoRulesObstructionAlgebra` + `0.4.RepairMinimality`
- Part 1 (RR-10: `Lex`, `lexAcc`, `Move`, `moveDecreases`, `moveTerminates`,
  6 independence countermodels): **kept** in `0.3`. No counterpart in
  `fm/lean/Aleph` or `fm/lean/AlephIR` (declaration-level search for the
  two-rule `Lex`/`Acc` system found only unrelated `Move` inductives).
- Parts 2–3 (repair locus AB34, warrant–authority AB33, minimality hierarchy
  AB36): **split** to `0.4.RepairMinimality`, namespace renamed. The two
  halves share no declarations (Part 2/3 material is `Init`-only and does
  not reference Part 1), so the split is exact. `collapsed_no_decoder` is a
  Bool-carrier elementary form of the obstruction argument, not a copy of
  `AlephCore.Kernel.O_blocks_factors` (different statement, no imports).

### `020` → `0.5` + `0.6` + `0.7`
- Parts 1–2 (UAWD `RelInterp` underdetermination, residual repair, raw IR;
  M0 lift/forget models, `no_upper_safe_eq`): **split** to
  `0.5.LiftForgetUnderdetermination`.
- Parts 3–5 (Suite B: `UnaryCut` law independence RR-5, residual
  composition/capacity RR-6, binary-vs-unary RR-8): **split** to
  `0.6.CutLawsAndResiduals`.
- Parts 6–7 (operads A29/A30; deterministic-local PR-box bound): **split**
  to `0.7.OperadAndLocalBounds`.
- All three parts are mutually independent (no cross-references; each is
  `Init`-only). No counterparts for `RelInterp`, `OneColorOperad`, or
  `no_local_pr_box` exist in `fm/lean/Aleph`, `fm/lean/AlephIR`, or the
  dotted `AlephCore` files (declaration-level search, this run). Sources
  remain the `experiments/006_below_above_outside_lean/` files named in
  each header.

### `030` → `0.8` + `0.9` + `0.10`
- Part 1 (executable search): **split** to `0.8.ExecutableObstructionSearch`,
  imports tightened to `AlephCore.«1.0.Core»` only (the part uses only
  `AlephCore.Kernel.O`). Header corrected (CA-04): the search is
  `findObstructionList` over explicit lists; canonical
  `Aleph.«0.2.3.1.8.FiberDescentClassifier»` owns the counterpart
  `findObstruction`/`findPartner` over `Aleph.Obstruction.O`.
- Parts 2–3 (interpretation/premise boundary; anhypostatic controls):
  **split** to `0.9.HostBoundaryControls`, now `Init`-only — this material
  uses nothing from `1.0.Core`/`1.1.Aleph` (verified by the build).
- Part 4 (alignment obstruction): **split** to `0.10.AlignmentObstruction`,
  imports unchanged (`1.0.Core`, `1.1.Aleph`). `fact_pos` is new here (no
  positivity lemma for `Aleph.Finite.fact` exists in `1.1.Aleph`);
  `fin_pigeonhole_lt` is a wrapper over canonical-in-`1.1`
  `Aleph.Capacity.fin_pigeonhole` with a different (strict-inequality,
  `Fin m → Fin r`) statement. Header and one docstring corrected
  (CA-05/CA-06).

## Importers rewired
- `atlas/ANA-000-ALEPH/lean4/lakefile.toml`: the 4 old roots replaced by
  the 9 new roots.
- `atlas/ANA-000-ALEPH/lean4/AlephCore.lean`: 4 import lines replaced by 9;
  55 `#print axioms` lines re-pointed to the new namespaces; the section
  comment updated. (Plus the unrelated prefix correction CA-08.)
- Repo-wide code search (GitHub code search, this run) found the old names
  outside `lean4/` only in prose surfaces: `atlas/ANA-000-ALEPH/*.md`
  ledgers/papers, `experiments/006_below_above_outside_lean/README.md`,
  `omega_engine/pmo/epics/*`. Those are historical/prose records, not
  importers; they were **not** rewritten (changing a change-log would
  falsify it). They are named here as the residual reference set.
- `AlephCore/AlephCheckMain.lean`, `check_shims.py`,
  `Historical/audit_axioms.py`: no references to the old names (checked).

## Repairs outside the four files (needed for the build gate)
Two pre-existing breaks on main, both in files this commission did not
rename, blocked the `lean4` build at base; both were repaired minimally and
are audited as CA-07/CA-08 in `CLAIMS_AUDIT.md`:
- `AlephCore/4.0.ConstructiveSynthesis.lean`: one `open` line named a
  nonexistent namespace; now opens the two in-file owners the section uses.
- `AlephCore.lean`: 62 `#print axioms` lines used `AlephCore.IrLedger.*` /
  `AlephCore.IrLedgerCounterexamples` / `AlephCore.PhysicsAscent` prefixes
  that name no constants; corrected to the canonical `One.*` owners in
  `fm/lean/Aleph`.

## Verification
- `lake build` in `atlas/ANA-000-ALEPH/lean4` (Lean v4.35.0, pinned by
  `lean-toolchain`): at base it failed (targets `AlephCore.«4.0.ConstructiveSynthesis»`
  and `AlephCore`, 17 + 62 errors); at the final tree it succeeds
  (111 jobs, 0 errors). The `AlephCore.lean` axiom audit runs against the
  new namespaces; no `sorry`/`admit`/custom `axiom` exists in the nine new
  files (grep, this run).
