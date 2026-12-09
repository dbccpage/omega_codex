# `0_asi` — Unified Finite Solver, Witness Tower, OpenTerms, and Quantum Core under `woland_swarm`

**AuthorityEffect:** `None`
**authorized_by:** `None`
**GenesisEffect:** `None`

Combines the core executable checks, solver specification, and `Init`-only Lean 4 formalizations from:
1. [0_jeremys_insanity](file:///c:/Users/a343o/source/repos/omega_codex_1/experiments/0_u0_u1_genesis_results/0_jeremys_insanity/README.md) (`0_woland_retinue_solver.md` 3-phase DDC protocol + `(φ₁, Γ₂)` mass separation + `ASI/OpenTerms.lean` + `ASI/nemotron.md` destructive two-bit complementarity),
2. [qm_reasoner](file:///c:/Users/a343o/source/repos/omega_codex_1/experiments/qm_reasoner/code/qr_finite.py) (exact `Fraction` tripotent rule Laplacians `r^3 = r`, `L^2 = 2L`, path constant zero-mode, uniform orbit overlaps, MaxEnt qubit expectation, ridge weights, and `authority_envelope`), and
3. [myasi](file:///c:/Users/a343o/source/repos/omega_codex_1/experiments/myasi/README.md) (`myasi.py` four-move witness tower, `check_tasks.py` conflict-graph chromatic minimum report width, `bisim_checker.py` BFS separation vs `InvariantRel` audit + `lamp_and_button` & `probe_system` controls, and `Myasi.lean`)

into one unified, standalone, fail-closed package under `experiments/woland_swarm/0_asi/` without altering any of the source folders.

## Directory Layout

- [code/zero_asi/types.py](file:///c:/Users/a343o/source/repos/omega_codex_1/experiments/woland_swarm/0_asi/code/zero_asi/types.py) — fail-closed `AuthorityEffect="None"`, 8-letter Woland DDC tape (`E,R,C,I,Λ,D,M,T`), provenance tags, non-`bool` exact `int`/`Fraction` validators, `(φ₁, Γ₂)` masses.
- [code/zero_asi/witness_tower.py](file:///c:/Users/a343o/source/repos/omega_codex_1/experiments/woland_swarm/0_asi/code/zero_asi/witness_tower.py) — MYASI demand accounting (`s_next = s - d + b`), 4-move `one_step`, and refusal controls.
- [code/zero_asi/conflict_chromatic.py](file:///c:/Users/a343o/source/repos/omega_codex_1/experiments/woland_swarm/0_asi/code/zero_asi/conflict_chromatic.py) — task-system conflict edges, exact backtracking `chromatic_number`, and report-width feasibility.
- [code/zero_asi/open_terms_bisim.py](file:///c:/Users/a343o/source/repos/omega_codex_1/experiments/woland_swarm/0_asi/code/zero_asi/open_terms_bisim.py) — BFS separation vs `InvariantRel` bisimulation audit covering `OpenTerms.Witness`, `lamp_button_device`, `probe_system`, `SystemSymmetry`, and Nemotron's destructive two-bit complementarity.
- [code/zero_asi/quantum_finite.py](file:///c:/Users/a343o/source/repos/omega_codex_1/experiments/woland_swarm/0_asi/code/zero_asi/quantum_finite.py) — exact `Fraction` finite linear algebra for tripotent swap Laplacians, orbit overlaps, MaxEnt qubit, and ridge regression.
- [code/zero_asi/solver.py](file:///c:/Users/a343o/source/repos/omega_codex_1/experiments/woland_swarm/0_asi/code/zero_asi/solver.py) — unified 3-phase `solve_problem` engine (`WIR -> Repair -> Structure + DDC Tape`) and `run_integrated_suite()`.
- [code/cli.py](file:///c:/Users/a343o/source/repos/omega_codex_1/experiments/woland_swarm/0_asi/code/cli.py) — JSON `--self-check` & summary `--demo` CLI.
- [code/tests/test_zero_asi.py](file:///c:/Users/a343o/source/repos/omega_codex_1/experiments/woland_swarm/0_asi/code/tests/test_zero_asi.py) — pytest suite verifying positive paths and explicit refusal controls.
- [lean4/ZeroAsiCore.lean](file:///c:/Users/a343o/source/repos/omega_codex_1/experiments/woland_swarm/0_asi/lean4/ZeroAsiCore.lean) — standalone `Init`-only Lean `4.33.0` core (`OpenTerms`, `Tower`, `QuantumFinite`, and single-variant `AuthorityEffect.none` firewall) with `#print axioms`.
- [verification_receipt.json](file:///c:/Users/a343o/source/repos/omega_codex_1/experiments/woland_swarm/0_asi/verification_receipt.json) — machine-recorded verification output (`AuthorityEffect: "None"`).

## Reproduction Commands

```powershell
py -3.12 -m pytest -q experiments/woland_swarm/0_asi/code/tests --basetemp=experiments/woland_swarm/0_asi/.pytest_tmp
py -3.12 experiments/woland_swarm/0_asi/code/cli.py --self-check
lake -d fm/lean env lean -DwarningAsError=true experiments/woland_swarm/0_asi/lean4/ZeroAsiCore.lean
```

## Claim Hygiene Summary

1. **What it supports:** Executable exact-rational checks and `Init`-only Lean `4.33.0` proofs for bounded witness-tower steps, chromatic report-width bounds, finite `OpenTerms`/adaptive bisimulation, finite tripotent/path Laplacian identities, and fail-closed `AuthorityEffect="None"` receipts inside `experiments/woland_swarm/0_asi/`.
2. **What it does not support:** General asymptotic theorems beyond finite checked witnesses, authorization or promotion of candidate edits, or empirical claims about external LLMs beyond the declared models.
3. **Narrowest defensible claim:** Under declared input terms and exact `int`/`Fraction` arithmetic, `0_asi` unifies the checked finite mechanisms and standalone Lean core statements of `0_jeremys_insanity`, `qm_reasoner`, and `myasi` under one `woland_swarm` fail-closed envelope.
4. **Next test needed:** Re-run the three reproduction commands after any edit to `experiments/woland_swarm/0_asi/`, remove `.pytest_tmp`, and update `verification_receipt.json`.
