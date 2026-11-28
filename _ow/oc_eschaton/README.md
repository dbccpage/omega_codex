# `_ow/oc_eschaton/` — Eschaton Seed Experiment, Replay Harness & Prompt Records

**AuthorityEffect:** None.

This directory holds the PR #610 seed experiment, its standalone Lean `v4.33.0` replay configuration, preserved model-exchange transcripts/receipts, and the updated Codex campaign prompt.

## Build-Status Classification

`ThreePointMapInvalidation.lean` is an **opt-in reproducible seed experiment**, not yet a root CircleCI `defaultTargets` library:
- CircleCI (`.circleci/config.yml`) currently compiles `PrimitiveDifference`, `MirrorNonIdentification`, and `ZeroEquivalence`.
- Reproducing the `ThreePointMapInvalidation` build and `#print axioms` census from a clean checkout uses the standalone sandbox configuration committed under [`replay/`](replay/) via [`replay_three_point.py`](replay_three_point.py).

## Replaying the Lean `v4.33.0` Build and Axiom Census

With `leanprover/lean4:v4.33.0` installed via `elan`, run from the repository root:

```sh
python _ow/oc_eschaton/replay_three_point.py
```

This script:
1. Verifies that [`DiffInterface.lean`](DiffInterface.lean), [`ThreePointMapInvalidation.lean`](ThreePointMapInvalidation.lean), [`verification/AuditThreePoint.lean`](verification/AuditThreePoint.lean), [`verification/lean_build_output.txt`](verification/lean_build_output.txt), and [`replay/lean-toolchain`](replay/lean-toolchain) match the SHA-256 digests recorded in the preserved historical receipt [`verification/lean_verification_receipt.json`](verification/lean_verification_receipt.json) (accounting for CRLF/LF line-ending normalization).
2. Stages [`replay/lean-toolchain`](replay/lean-toolchain), [`replay/lakefile.toml`](replay/lakefile.toml), `Derivation/DiffInterface.lean`, `Derivation/ThreePointMapInvalidation.lean`, and `Derivation/AuditThreePoint.lean` into an isolated ephemeral directory.
3. Executes `lake build --rehash Derivation.ThreePointMapInvalidation` and `lake env lean Derivation/AuditThreePoint.lean`.
4. Verifies exit status `0`, zero `sorryAx` / custom axioms, and exact agreement with [`verification/lean_replay_receipt.json`](verification/lean_replay_receipt.json).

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
- `replay/` (`lean-toolchain`, `lakefile.toml`) & `replay_three_point.py` — Standalone reproducible Lean `v4.33.0` staging and replay harness.
- `verification/lean_verification_receipt.json` & `verification/lean_build_output.txt` — Preserved original host run artifacts (untouched).
- `verification/lean_replay_receipt.json` — Deterministic receipt produced and verified by `replay_three_point.py`.
- `prompt_0001/`, `prompt_0002/` — Preserved prompt dispatches, raw responses, and API receipts (`gpt-6.2-astra`, `nvidia/nemotron-3-ultra-550b-a55b`, `gpt-6.2-sol`, and Sakana `429` quota log).
- `Codex_Eschaton_Reconstruction_Prompt.md` — Updated campaign prompt for Codex incorporating PR #610 seed repairs, the 5-member team operating model, and the Epic/Saga/Story plan.

