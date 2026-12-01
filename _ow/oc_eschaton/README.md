# `_ow/oc_eschaton/` — Eschaton Seed Experiment, Replay Harness & Prompt Records

**AuthorityEffect:** None.

This directory holds the PR #610 seed experiment, the standalone Lean `v4.33.0` replay script, and the updated Codex campaign prompt.

## Build-Status Classification

`ThreePointMapInvalidation.lean` is an **opt-in reproducible seed experiment**, not yet a root CircleCI `defaultTargets` library:
- CircleCI (`.circleci/config.yml`) currently compiles `PrimitiveDifference`, `MirrorNonIdentification`, and `ZeroEquivalence`.
- [`replay_three_point.py`](replay_three_point.py) still names the sandbox files `replay/lean-toolchain` and `replay/lakefile.toml`. Those files are not in this directory, so the script does not complete a clean-checkout replay from the current tree.

## Replaying the Lean `v4.33.0` Build and Axiom Census

[`replay_three_point.py`](replay_three_point.py) checks SHA-256 digests, stages `replay/lean-toolchain` and `replay/lakefile.toml` with the derivation sources, and runs `lake build` plus the axiom census. Those two sandbox files are not in this directory, so this command does not complete here:

```sh
python _ow/oc_eschaton/replay_three_point.py
```

The preserved receipts remain [`verification/lean_verification_receipt.json`](verification/lean_verification_receipt.json) and [`verification/lean_replay_receipt.json`](verification/lean_replay_receipt.json). The replay receipt still records the digests of the removed sandbox files.

To run the standalone three-point finite enumeration check directly:

```sh
python _ow/oc_eschaton/check_three_point.py
```

For the full nine-check educational test suite and SHA-256 packet audit, run:

```sh
python education/4_genesis_primitives/omega_codex_eschaton/lesson_checks.py
```

## Directory Contents

- `DiffInterface.lean`, `ObsDescent.lean`, `Compression.lean`, `PrimitiveCore.lean` — Pinned read-only reference copies from `dbccpage/19L57G1` @ `f7bc4af97ed616c9f03c791dc038ae65146bd9ff`.
- `ThreePointMapInvalidation.lean`, `check_three_point.py` — Seed three-point map-invalidation counterexample and `ClosureStep.PreservesMaps` characterization.
- `replay_three_point.py` — Replay script. It still looks for `replay/lean-toolchain` and `replay/lakefile.toml`, which are not in this directory.
- `verification/lean_verification_receipt.json` & `verification/lean_build_output.txt` — Preserved original host run artifacts (untouched).
- `verification/lean_replay_receipt.json` — Deterministic receipt produced and verified by `replay_three_point.py`.
- `Codex_Eschaton_Reconstruction_Prompt.md` — Updated campaign prompt for Codex incorporating PR #610 seed repairs, the 5-member team operating model, and the Epic/Saga/Story plan.

