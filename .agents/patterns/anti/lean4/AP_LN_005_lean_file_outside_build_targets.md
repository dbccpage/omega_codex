---
pattern_id: AP_LN_005
name: lean_file_outside_build_targets
category: anti_pattern
operad_type: AntiMorphism
operad_source_colours: ["Proof"]
operad_target_colour: "Witness"
operad_arity: 1
operad_residual: "contractive"
dual_pattern: HP_LN_005_every_lean_file_has_a_target
language: lean4
authority_effect: None
---

# Anti-Pattern: Lean File Outside Build Targets (`AP_LN_005`)

## Description

A `.lean` file sits in a Lake package folder, and no target builds or imports it. A green `lake build` then says nothing about it, while papers and ledgers can still cite its theorems.

## Detection Signature

`python omega_engine/moscow/operads/skills/techne-code-lean4-anti-patterns/scripts/lean4_anti_pattern_auditor.py --package <folder> --path <folder> --check` follows the roots, globs and imports of the folder's lakefile, and of child lakefiles whose `srcDir` is the folder. Globs are read as Lake reads them: when `globs` is given the roots are not built for that reason, `A.*` is `A` with all its submodules, and `A.+` is the submodules alone. A file that is not reached is a finding unless the folder's README lists it under "Not built".

## Hazard & Failure Mode

29 of 86 Anomalon files did not compile while the build was green. Some held chat text, a second import header or a statement cut in half.

## Limits

Only files directly in the package folder are checked. A listed file is an open obligation, not a cleared one.

## Regression Case

`test_lean_statement_shapes.py::test_unbuilt_file_is_reported` and its clean twin; `test_roots_and_globs_follow_lake`, whose expected lists are compared with a real `lake build`.

## Dual Healthy Pattern

See [HP_LN_005_every_lean_file_has_a_target](../../helpful/lean4/HP_LN_005_every_lean_file_has_a_target.md).
