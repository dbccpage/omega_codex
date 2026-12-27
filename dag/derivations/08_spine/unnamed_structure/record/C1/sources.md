# C1 source audit

Read-only baseline: omega_codex
`0fe1da579f0bb67baf650fe6ee79447f995c61bc`.
All paths below are relative to that revision unless another revision is stated.
C1 changes no existing source, archive, manifest, DAG node, or spine rung.

## Required reading completed

- `fm/lean/PrimitiveDifference.lean`.
- From `lean4/WitnessedDifference/`: `PointingFloor.lean`,
  `Beginning.lean`, `TwonessSupply.lean`, `PointingExtraction.lean`,
  `PointedInitiality.lean`, `MorphismClasses.lean`, `NineReadings.lean`,
  `LocatedCellPrices.lean`, `ApartnessSchemaPrices.lean`,
  `ExchangeSignCharacter.lean`. These files were read in full.
- `dag/codex_spine.json`, including R1 and R2.
- In `dag/derivation_dag.json`: OWE-01, 02, 03, 04, 07, 200, 201, 202,
  350; DER-45, 90, 102, 103, 330, 331, 333, 335, 337, 400, 401, 402, 403.
- `../../../../01_pregenesis/der_333_beginning_record_first_50_steps.md`, sections 1 and 2.
- All files in `research/involution_primitive/`: README, EXISTING_WORK_AUDIT,
  FINDINGS, the Gemini and WIR prompts, the Fable answer, the three Lean check
  files, the two axiom reports, and the two historical registration scripts.
  The scripts were read as historical text and were not executed.
- The archived Genesis files `PrimDiff.lean`, `Apartness.lean`,
  `Breaking.lean`, and `PrimitiveCats.lean`, in
  `atlas/archive/020_finite_obstruction_calculus/030_genesis/lean4/Derivation/`,
  were read in full.
- The locally supplied `research/unnamed_structure/PRIMITIVE_VERDICT.md`
  and the C1 task prompt were read. They are review inputs, not theorem evidence.
  The verdict was an untracked file in the original checkout and was preserved.

## Prior-claim search

The prompt's `../../../../integration/legacy_2026-11-09/claim_registry.json`
path has moved. The owning file at this baseline is
`dag/derivations/integration/legacy_2026-11-09/claim_registry.json`.
Its source pins are 19L57G1 at
`217130a61a1c591d42f746f7508ffa27b6f7b03b` and H3V7N5QF at
`e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.

Before implementation, the registry and `lean4/` were searched for bills,
interpretation order/collapse, local initiality, re-housing, atom claims,
subsingleton bounds, and the Genesis source names. Existing results are
identified in REPORT.md. The search is a source audit, not proof of novelty.

The review's “atom in three classes” inference was not used as an assumption.
DER-401 names three no-creation classes and disclaims a general minimum.
The review's no-container inference also needs its re-housing class:
DER-333 requires surjectivity to retain full support.

## Shared C2 dependency

C2 was absent at the initial branch check, then published during C1's validation.
The final C1 file imports its shared type; the temporary local fallback was
replaced before the final run and commit.

- Branch: `codex/unnamed-c2`.
- Pin: `589516215f268ba600eee672fb5055997e0f5063`.
- Source: `../../../../../../fm/lean/Aleph/0.0.2.5.0.UnnamedStructure.lean`.
- The full Lean file and REPORT.md were read.
- Reused type: `Unnamed.Unpointed`; reused model: `Unnamed.boolModel`.
- Its `Ends` fields supply an involution, fixed-point-freeness, and a
  proposition asserting single-orbit coverage. The last field supplies
  inhabitance in C1's `u0_scope`.

The C1 runner reads this exact commit with `git show`, writes a build-only copy
under `.lake/c1-dependencies/`, and checks that one dependency before C1.
It does not copy tracked C2 files into this branch or modify the sibling worktree.
C6 must combine C2 with C1. The receipt records the normalized source hash.

## Import-cache boundary

The main-module oleans were reused from the original checkout's
`.lake/build/lib/lean`. The eight owning Lean sources below had matching
SHA-256 hashes in that checkout and the C1 baseline. This comparison is not
a fresh rebuild of those imports. The fresh checks cover the pinned C2 module,
Yardstick, the falsity certificates, and the rejected mutants.

| Main module | Source SHA-256 |
|---|---|
| WitnessedDifference.Beginning | `854148c786068400b3ebbe0301d20fca9d0dfa0216c55d17c2738658b72b1ef1` |
| WitnessedDifference.TwonessSupply | `512c2c6d699e2440782dc56234a172a615f4ce3adb3a77ec6d8cae3416dbab57` |
| WitnessedDifference.PointingFloor | `d5951b61764ce8df872c37b3ed29f73bf692c1c8ecaf9079dd8cbedde1207b85` |
| WitnessedDifference.LocatedCellPrices | `2b4854e8053c3d53ebbc12479bd10ce2a1efaed3f9c9e1012186d34123c01c48` |
| WitnessedDifference.NineReadings | `55cf3cb997bcf9095bc21cb2d5f010d157ccd7cca64274b232741ab8ee74ae1f` |
| WitnessedDifference.PointedInitiality | `24772d5e1cc4fed36d1f362fe41ae1d0feaea12d451db709f4bb12253d4dfd8a` |
| WitnessedDifference.ApartnessSchemaPrices | `36a38c5c21bf06efb5804295aac45cc572fdbff4932b90ef05b996dfb85526f5` |
| WitnessedDifference.PointingExtraction | `9a7c728b7798f447a066e31e5a5a0d94c9ae10c011c1b9e7ce9f61618727f5da` |

No source in the old Genesis repositories was rebuilt. No Rust suite,
full Lake build, Python, Docker, or WSL was run for C1.
