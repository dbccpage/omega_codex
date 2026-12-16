# Relativity absorb crosswalk — dbccpage/omega_codex pin abc966fa

AuthorityEffect: None. Staged only; nothing pushed, moved, or deleted.
Relationship and verification status are separate fields throughout.

## Census (recomputed from raw/ bodies at pin)

- `fm/lean/Sciences/Physics/Relativity/`: 16 files. 7 already annexed at
  `fm/lean/Aleph/Sciences/Relativity/` (344 decls, in aggregate via
  `Aleph.Sciences`), Sciences originals are 9-line forwarding shims.
- Residue 9 files, 263 decls (173 theorems), all Mathlib-importing, unrooted.
- Declaration census is line-anchored regex over comment-stripped source
  (private/attribute-generated decls may be missed); not a kernel census.

## Owner recovery (statement level, scope stated)

- Qualified-name overlap residue ∩ annex: none, except the private
  `l5aProvenance` string def present in 3 residue files and in annex
  modules under different module names (private, not a shared owner).
- Bare-name overlap residue ∩ annex: only `l5aProvenance`.
- Sampled Aleph numbered-owner namesake search (`search_code`,
  `path:fm/lean/Aleph`, main index): `lambdaResidual`, `NatTransportCell`,
  `cayleyMengerAreaSq`, `effectiveScalarCurvature`, `vertexKineticTerm`,
  `ulpAbsorbedAdd` — each hits only `Aleph/Sciences/SCIENCES_INVENTORY.md`
  (the inventory listing itself), no numbered owner. Sampled namesakes are
  leads only; this does not establish that no duplicate exists anywhere in
  Aleph. Full declaration-level census against the whole Aleph aggregate
  closure remains owed before calling this a consolidation.
- Annex theme leads checked and not equivalent: annex `hingeOf`/`Hinge`
  (BoxRegge/ReggeWdw structures), `CdtSimplexType`, `intervalEntropy` /
  `happy_patch_380_intervals_entropy_vs_mincut` (HappyMincut) — none has
  the residue statements' domains/hypotheses.
- Intra-residue duplicate definitions (preserved, not merged in this
  slice; consolidation is a separate decision):
  `CosmologicalCouplingReplay.symTensorComponents` and
  `LossLedgerAssociativity.symmetricTensorComponents` are both
  `d * (d + 1) / 2`; `GravityProxyVsReggeSum.standardSimplexCount` and
  `LossLedgerAssociativity.simplexFaceCount` are both `choose (d+1) (k+1)`.
- Atlas duplicates: every residue file also exists byte-identically
  (blob SHA verified for CosmologicalCouplingReplay `58549d63db17` and
  GaugeGroupGravityChecks `0e6c002b1b08`; filename search shows exactly
  the two paths for all 9) at
  `atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/lean4/`.
  Atlas copies are untouched; whether they rewire to the new owners or
  stay as paper deposits is Jeremy's call (deletion/rewire owed, ledgered).

## Per-file verdicts

| file | verdict | relationship | verification |
|---|---|---|---|
| CosmologicalCouplingReplay | ported core-only → `Aleph.Sciences.Relativity` | same statements (ℚ→Rat notation), proofs re-discharged | Lean 4.33.0 + 4.35.0 standalone PASS; axiom audit in README |
| FieldEquationConstraintReplay | ported core-only → `Aleph.Sciences.Relativity` | same | same |
| LossLedgerAssociativity | ported core-only → `Aleph.Sciences.Relativity` | same; `Nat.choose`→private `chooseCore` | same |
| GravityProxyVsReggeSum | ported core-only → `Aleph.Sciences.Relativity` | same; bare `FiniteQFTAndGravity`→`Aleph.Sciences.Relativity.FiniteQFTAndGravity`; `Nat.choose`→private `chooseCore`; `|x|`→`x.abs` | same |
| GaugeBlackHoleRegularityObstructions | bridge-external → `Aleph/AlephExternal/` | statements verbatim; bare imports qualified (below) | NOT built (no Mathlib in fm/lean package; fence in MIGRATION_LEDGER) |
| GaugeConnectionMetricChoices | bridge-external → `Aleph/AlephExternal/` | verbatim + banner | NOT built (same fence) |
| GaugeCosmologyWorldlineObstructions | bridge-external → `Aleph/AlephExternal/` | verbatim + banner | NOT built (same fence) |
| GaugeGravityMeasurementObstructions | bridge-external → `Aleph/AlephExternal/` | verbatim + banner | NOT built (same fence) |
| GaugeGroupGravityChecks | bridge-external → `Aleph/AlephExternal/` | verbatim + banner | NOT built (same fence) |

Ported theorems: 42/42 (12+10+10+10), 0 fenced. Added private helpers
only: `sqPosOfNeZero`, `sqNonnegCore` (×3 files), `chooseCore` (×2 files).
Statement-header diff original vs ported: identical modulo ℚ→Rat
(script-checked). Proof tactic map: `ring`/`linarith`/`norm_num`/
`field_simp` → core `grind`; `sq_pos_of_ne_zero`/`sq_nonneg`/`div_pos`/
`pow_ne_zero`/`div_ne_zero`/`mul_ne_zero`/`mul_eq_zero`/`sq_eq_zero_iff`
→ core `Rat` lemmas or `grind`; `conv_lhs` → `rwa [← heq]`;
`norm_num [defs]` → `dsimp only [defs]; grind` (+ `Rat.abs_of_nonneg`
for the sub-cutoff abs goal). No `sorry`/`admit`/`axiom`/`native_decide`/
`Float` (grep clean outside doc prose; `naiveFloatAdmitted` is a Bool field).

## Bridge-external classification (5 ℝ/ℂ files)

AlephExternal convention at pin (verified): 99 flat numbered files in
`fm/lean/Aleph/AlephExternal/`, no subdirectories, no own lakefile or
toolchain, not imported by `Aleph.lean` aggregate, not rooted in
`fm/lean/lakefile.toml` (zero `AlephExternal` hits; zero `require`, no
Mathlib in the package). 15 of the 99 import Mathlib directly — they are
unrooted/unbuilt in fm/lean as written, exactly the fence the 5 staged
files inherit. Banner convention: module doc with AuthorityEffect: None,
origin/restates line, "reading address is a filing address". Staged files
keep their unnumbered names (no number assigned — numbering is Jeremy's /
the estate's, not invented here).

| file | decls/thms | Mathlib structure needed |
|---|---|---|
| GaugeBlackHoleRegularityObstructions | 40/33 | whole `import Mathlib`; ℝ, `Real.log/cos`, `Filter`/`MeasureTheory`/`ENNReal`, derivatives; plus `C750B01.AlgebraicSpectrum/entropy` and `NoSignalling.*` (below) |
| GaugeConnectionMetricChoices | 43/36 | ℝ, `ContinuousLinearMap` (`→L[ℝ]`), `ContDiff`, `fderiv`, `Submodule`/`LinearMap.ker`, projection |
| GaugeCosmologyWorldlineObstructions | 44/27 | ℝ/ℂ, `Real.exp/cos/pi`, `Circle`, Projectivization (CP/RP quotients), Matrix det/notation, PiL2 inner product, compactness |
| GaugeGravityMeasurementObstructions | 38/28 | ℝ/ℂ, Projectivization, Matrix det/trace/notation, `Complex.exp`/Circle |
| GaugeGroupGravityChecks | 9/7 | ℂ, Matrix `specialUnitaryGroup`/det, Lie algebra/subalgebra of matrices, group actions, projection |

Unresolved bare imports (GaugeBlackHoleRegularityObstructions only),
resolved at pin by qualification, statements untouched:
- `import EntropyDichotomy` → `import Math.Probability.EntropyDichotomy`
  (file exists; namespace `C750B01`, used as `C750B01.AlgebraicSpectrum`,
  `C750B01.entropy` — not a dead import).
- `import NoSignalling` → `import Math.QuantumInfo.NoSignalling`
  (file exists, core-only, namespace `NoSignalling`, heavily used).
Both qualifications resolve iff the rooting package has `srcDir` at
`fm/lean` (the bridge proposal in MIGRATION_LEDGER does). In fm/lean
itself they remain unrooted.

Right home: `Aleph/AlephExternal/` per Jeremy's addendum (bridge-external
pattern), NOT `Math/AlephMathlibBridge` as a file home — that package is
the rooting/build vehicle (it `require`s mathlib4 @ d13f23b7, toolchain
v4.34.1, registers `ProjectionObstruction.*` roots incl.
`GaugeClassificationMathlib` in its own lean_lib). Proposal: additive
lean_lib there rooting the 5 AlephExternal modules (exact text in
MIGRATION_LEDGER). No staging inside AlephMathlibBridge itself.
