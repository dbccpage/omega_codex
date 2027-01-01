# Muse: weekend clean-up of the MUB6 and GR papers

Repo: `dbccpage/omega_codex`. Read `CLAUDE.md` and `AGENTS.md` first. All facts below were checked on `main` at `a26888ee9b` (2026-12-31).

**Limits.** Use at most two cheap agents, one per part. Script the file matching; do not read thousands of files. Do not delete, move or rename anything. Do not write new proofs. If a claim has no match, write `UNMAPPED` with one line saying why. Never guess.

## Part A: MUB6 reference maps (agent 1, new branch from `main`, one PR)

Both target files are empty (0 bytes):

- `atlas/ANA-310-MUB6/paper_lean_reference_map.yaml`
- `atlas/ANA-310-MUB6/paper_rust_reference_map.yaml`

Copy the format of the two maps in `atlas/ANA-010-NORMAL-FORMS/`. Make one entry for each of the 30 claims `MUB-01` to `MUB-30` in `atlas/ANA-310-MUB6/paper/paper_claim_ledger.md`. The 40 nodes in `paper/dag/mub_derivations_dag.json` already link claims to evidence files, so start there. Many of its paths are old: `fm/lean/MUB/X.lean` is now `fm/lean/Math/MUB/X.lean`, and `code/rust/math/mub/...` no longer exists.

**Lean map**

- Canonical root: `fm/lean/Math/MUB` (3,728 Lean files). 3,386 of them start with `OaiMub_` and are generated proof pieces: list them as one group.
- `atlas/ANA-310-MUB6/implementation/lean4` has the same 3,728 file names on `main`. All but 9 are identical: `CombinatorialGluing`, `ConditionalGap`, `DirectProductBenchmark`, `Mub6L1SnTower`, `QuantGapHeight`, `QuantGapHeightProof`, `QuantGapReduction`, `QuantGapTriples`, `QuantGapWitness`. For each, say in the PR what differs. Do not pick a winner.
- In `atlas/ANA-300-TFQM/lean4`, 121 files have "mub" in the name and 100 are already identical in the canonical root. Review only the other 21 and add those that support a claim.
- Confirm each named theorem exists in its file. Record a build result only if you ran the build.

**Rust map**

- The paper's Rust is `atlas/ANA-310-MUB6/implementation/code/rust` (176 files, its own crate). Map claims here first.
- `src/physics/quantum_physics/mub` (25 files) is a different, smaller library of general finite MUB code. Add it where it supports a claim.
- `src/physics/quantum_physics/lib.rs` compiles `representations/mub.rs`, not `mub.rs` or `mub/`. After ignoring import names, spacing and origin comments, 22 of the 25 submodules match their copy in `representations/mub/`. Describe the differences in the other 3 (`carrier.rs`, `hilbert_transport.rs`, `odd_prime_weyl.rs`) and in `mub.rs` itself. Recommend which copy to keep; do not remove either.
- Run `cargo test` in `implementation/code` and record the real result.

**Keep `implementation/code`.** `atlas/ANA-310-MUB6/code` does not exist, and this is the nearest match. The README, paper, ledger and proof graph point to it, and 6 of its Rust files have no identical copy in the `src/` archives.

## Part B: GR paper list (agent 2, reports only)

Work from PR #1914's branch, `claude/project-thread-lqwmcf`. Leave that PR unmerged. Write one new file on that branch, `atlas/ANA-200-SR-GR/docs/src_to_paper_worklist.md`, with one row per source file: path, what it computes, existing copy or Lean match, recommendation.

1. **`src/physics/relativity` (93 files).** Take the rows from `atlas/000_SRC_CLASSIFICATION_AUDIT.json` whose `location` starts with that path. It marks 42 `MOVE_TO_PAPER` and 51 `RETIRE_CANDIDATE`. It was made by a script, so check each one against the branch.
   - `null_cone_replay`: the branch has reorganised this code under `code/rust/src/null_cone`. Check nothing was lost.
   - `general_relativity`: 33 files have no file of the same name in the paper. Say which ones a paper claim uses. Do not recommend moving the rest just because they exist.
   - `src/physics/quantum_physics/Cargo.toml` depends on `general_relativity`, so moving it would break that link.
2. **`src/physics/quantum_physics/gravity` (11 files).** Decide which results deserve Lean in the GR paper. Starting guesses from file headers and theorem names, to confirm:

| Rust file | Lean to compare first | Starting guess |
| --- | --- | --- |
| `regge_walk.rs`, `regge_walk/metric_return.rs` | GR `Reasoning/WalkHolonomy`, `GR002/ReggeDeficit`, `WitnessedDifference/MetricInducedReggeHolonomy` | Best fit for GR; look for gaps |
| `quantum_regge_bridge.rs` | GR `GR002/PonzanoRegge6j` | GR, only parts the paper claims |
| `regge_gravity_ghz_chern_finite_maps.rs` | TFQM `FiniteQFTAndGravity`, `GravityProxyVsReggeSum` | Light bending and perihelion to GR; GHZ and Chern stay in QM |
| `spin_structure_obstruction.rs` | No clear match found | Possible new Lean target |
| `spin_area_spectrum.rs` | TFQM `FrontierAreaSpectrum` | Already has Lean; stay in QM |
| `finite_spinfoam*.rs` (3 files) | TFQM `DiscreteSpinfoamAmplitudes`, `SpinfoamBoundaryUnitarity` | Already has Lean; stay in QM |
| `simplicial_entropy_schedule.rs` | TFQM `SimplicialAreaLawPageCurve` | Already has Lean; stay in QM |
| `simplicial_grav.rs` | None checked | Runner code; probably no Lean |

## Known breakage, do not fix here

`src/physics/quantum_physics` does not build: its `Cargo.toml` points to `code/rust/...`, which is not in the repo. Report it and move on.

## Done when

- Both MUB6 maps parse as YAML, cover all 30 claims, and every path in them exists (check with a script).
- The GR worklist has 93 + 11 rows.
- The final report is under 200 words: what was mapped, what is `UNMAPPED`, and the decisions Jeremy needs to make.
