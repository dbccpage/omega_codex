# Combined `glm/` + `genesis_original/` + `cosmos/` Package

> **AuthorityEffect: None.** This folder holds the combined artifacts produced by running [0_woland_retinue_solver.md](../0_woland_retinue_solver.md) across `glm/`, `genesis_original/`, and `cosmos/` over 4 solver loops (`<= 5` loop cap). All source files in `glm/`, `genesis_original/`, and `cosmos/` remain untouched.

## Files

| File | Role | Status |
| --- | --- | --- |
| [Combined.lean](Combined.lean) | Core Lean 4 module scoping `Combined.GLM` (`61` named decls + `3` `example`), `Combined.GenesisOriginal` (`325` named decls + `1` `instance`), `Combined.Cosmos` (`19` named decls), and `Combined.Bridge` (`18` named decls) (`0 sorry`, `0` custom axioms across all `204` theorems — `191` plain + `4` `@[simp]` + `9` `private`; choice-free `204/204` on Lean `4.33.0`, `200/204` on `4.35.0`, `197/204` on `4.36.0`) | Compiled under Lean `4.33.0`, `4.35.0`, and `4.36.0` (`-DwarningAsError=true`) |
| [combined.py](combined.py) | Unified Python witness runner importing `chain.py`, `open_owe05.py`, and `cosmos.py` directly, adding `glm` finite witnesses, an exact-rational (`Fraction`) cochain primal-dual verifier (`d1 * d0 = 0`), and strict `woland.ddc_solver_run.v1` tape checks | Tested via `test_combined.py` |
| [test_combined.py](test_combined.py) | Unit tests for declaration linkage, no `sorry`/axioms, Python witnesses, cochain primal-dual optimality, hostile solver-tape negative controls, `combined_spec.md` / `solver_run.json` parity, file inventory, and Claim Hygiene / `terms` checks | Passing |
| [solver_run.json](solver_run.json) | Append-only `woland.ddc_solver_run.v1` DDC operation tape across 4 solver loops (`(7/1, 6/1) -> (5/1, 0/1) -> (3/1, 0/1) -> (1/1, 0/1) -> (0/1, 0/1)`, `Terminalized`) | Verified by `verify_solver_tape` |
| [combined_spec.md](combined_spec.md) | 4-section Woland solver output, explicit finite cochain complex, complete source-file inventory across all 3 folders, preserved `KILL`/`KEEP_AS_KILL`/`blocked` rows, and Claim Hygiene summary | Current |
| [BALLOT_RESOLUTION.md](BALLOT_RESOLUTION.md) | Peek-Day resolution of `D1–D16` (`glm`) and Section 6 (`genesis_original`) against `experiments/riemann_hypo/docs/mssn_tower_arithmetic_research/`, `dag/derivations/02_genesis/genesis_proofs.md`, `GENESIS.md`, and `03_review_glyph_growth.md` | Ready for sign-off before `dag/` wiring |

## How to Run

From the repository root:

```powershell
elan run leanprover/lean4:v4.33.0 lean -DwarningAsError=true experiments\0_u0_u1_genesis_results\0_jeremys_insanity\combined\Combined.lean
elan run leanprover/lean4:v4.35.0 lean -DwarningAsError=true experiments\0_u0_u1_genesis_results\0_jeremys_insanity\combined\Combined.lean
elan run leanprover/lean4:v4.36.0 lean -DwarningAsError=true experiments\0_u0_u1_genesis_results\0_jeremys_insanity\combined\Combined.lean
py -3 -m unittest discover -s experiments\0_u0_u1_genesis_results\0_jeremys_insanity\combined -p "test_*.py" -v
py -3 -m unittest discover -s experiments\0_u0_u1_genesis_results\0_jeremys_insanity\genesis_original -p "test_*.py" -v
py -3 experiments\0_u0_u1_genesis_results\0_jeremys_insanity\cosmos\test_cosmos.py
py -3 experiments\0_u0_u1_genesis_results\verify.py
```

## Claim Hygiene Summary

1. **What this package supports:** Combined, non-destructive Lean 4 and Python execution across `glm/`, `genesis_original/`, and `cosmos/` inside scoped namespaces (`Combined.GLM`, `Combined.GenesisOriginal`, `Combined.Cosmos`, `Combined.Bridge`), machine-checked bridge theorems and counter-witnesses across Lean `4.33.0`, `4.35.0`, and `4.36.0`, exact-rational cochain primal-dual verification (`d1 * d0 = 0`, `Phi1`, `Gamma2`), preserved `KILL`/`KEEP_AS_KILL`/`blocked` records, and a verified `woland.ddc_solver_run.v1` operation tape (`solver_run.json`).
2. **What it does not support:** Merging incompatible definitions under unqualified names (such as equating `GLM.Ground` with `G05` or equating `GLM`'s `Universe.S` with `Cosmos.G39` or repository `S(n)`), repairing `G06` (`KILL`), resolving `OWE-05` without supplied terms, or discharging open external items listed in `01_review_mark_and_reader.md`–`10_review_findings_and_chain_arbitration.md`, `source_inventory.json`'s removed `grok/` raw tree, `D1–D16`, or `experiments/riemann_hypo`.
3. **Narrowest defensible claim:** Scoping the three source folders into `Combined.{GLM, GenesisOriginal, Cosmos}` and adjoining `Combined.Bridge` plus `combined.py` eliminates the cross-folder compilation, namespace, bridge, exact-cochain, and Python-coverage integration obstructions within 4 solver loops (`<= 5`), while leaving domain-level no-go witnesses intact and out-of-window obligations open.
4. **Next test needed:** Confirm the resolutions in [BALLOT_RESOLUTION.md](BALLOT_RESOLUTION.md) (`D1–D16` in `glm/jeremys_insanity.md` and Section 6 in `genesis_original/jeremys_insanity.md`) and supply explicit terms for any open targets under `experiments/0_u0_u1_genesis_results/dag`.
