# Pass 2, slice 06_mub, part_10

- Sources: `anomalon/omega_engine/crates_rs/omega_mub/src` at cdbd787a9f ("A") and `theory_of_finite_quantum_mechanics/code/rust/src/mub` at e45ed2e13 ("T").
- Files in the list: 26 (2 A/T pairs and 22 T-only files).
- Skipped as already reviewed in `slice_06_mub.md`: 26. Every file in this part has a verdict row in the first-pass table.
- Read in full in this pass: 0.

## Findings table

No new rows. The first-pass rows that cover this part are:

| Files | First-pass verdict |
|---|---|
| A:`python.rs`, T:`python.rs` | SKIP |
| A:`runtime_adapter.rs`, T:`runtime_adapter.rs` | SUSPECT (weak) |
| T:`bin/mub_collar_solver.rs`, T:`bin/mub_deltoid_cusp_verifier.rs`, T:`bin/mub_frame_potential_verifier.rs`, T:`bin/mub_hyper_gramian_verifier.rs`, T:`bin/mub_quad_incompatibility_verifier.rs` | SKIP |
| T:`build.rs` | SKIP |
| T:`mod.rs` | SUSPECT |
| T:`native/mub6_rectangular_exclusion_solver.rs` | SUSPECT |
| T:`native/mub6_fourier_landing_verifier.rs` | SUSPECT |
| T:`native/mub6_gluing_bridge_verifier.rs` | SUSPECT |
| T:`native/mub6_option_b_master_assembly.rs` | SUSPECT |
| T:`native/mub6_column_gauge_verifier.rs` | SUSPECT |
| T:`native/mub6_atlas_gluing_verifier.rs`, `mub6_balance_system_solver.rs`, `mub6_bianchi_contraction_solver.rs`, `mub6_chunked_reflection_engine.rs`, `mub6_curvature_wall_solver.rs`, `mub6_deltoid_cusp_collar_solver.rs`, `mub6_flat_moment_extractor.rs`, `mub6_moment_flatness_verifier.rs`, `mub6_nerve_homotopy_solver.rs`, `mub6_smale_sentry_inspector.rs` | SUSPECT (one shared row) |

## Not read

Nothing was due. One gap is left by the skip rule and is recorded here so it is not lost: the first pass read T:`python.rs` and T:`runtime_adapter.rs` in full, but listed A:`python.rs` (415 lines) and A:`runtime_adapter.rs` (316 lines) under "Partial (T twin read; A-only lines not read)". Their rows name both copies, so they were skipped here. The A-only lines of those two files remain unread by any pass. The twin-only files for these pairs (58 and 44 T-only lines) were not opened in this pass either.

## Read log

- `A:python.rs` (415): skipped, row in first pass (A-only lines unread, see above)
- `T:python.rs` (195): skipped, row in first pass
- `A:runtime_adapter.rs` (316): skipped, row in first pass (A-only lines unread, see above)
- `T:runtime_adapter.rs` (317): skipped, row in first pass
- `T:bin/mub_collar_solver.rs` (58): skipped, row in first pass
- `T:bin/mub_deltoid_cusp_verifier.rs` (57): skipped, row in first pass
- `T:bin/mub_frame_potential_verifier.rs` (57): skipped, row in first pass
- `T:bin/mub_hyper_gramian_verifier.rs` (57): skipped, row in first pass
- `T:bin/mub_quad_incompatibility_verifier.rs` (58): skipped, row in first pass
- `T:build.rs` (5): skipped, row in first pass
- `T:mod.rs` (68): skipped, row in first pass
- `T:native/mub6_atlas_gluing_verifier.rs` (39): skipped, row in first pass
- `T:native/mub6_balance_system_solver.rs` (48): skipped, row in first pass
- `T:native/mub6_bianchi_contraction_solver.rs` (41): skipped, row in first pass
- `T:native/mub6_chunked_reflection_engine.rs` (46): skipped, row in first pass
- `T:native/mub6_column_gauge_verifier.rs` (76): skipped, row in first pass
- `T:native/mub6_curvature_wall_solver.rs` (39): skipped, row in first pass
- `T:native/mub6_deltoid_cusp_collar_solver.rs` (44): skipped, row in first pass
- `T:native/mub6_flat_moment_extractor.rs` (35): skipped, row in first pass
- `T:native/mub6_fourier_landing_verifier.rs` (108): skipped, row in first pass
- `T:native/mub6_gluing_bridge_verifier.rs` (42): skipped, row in first pass
- `T:native/mub6_moment_flatness_verifier.rs` (50): skipped, row in first pass
- `T:native/mub6_nerve_homotopy_solver.rs` (41): skipped, row in first pass
- `T:native/mub6_option_b_master_assembly.rs` (50): skipped, row in first pass
- `T:native/mub6_rectangular_exclusion_solver.rs` (347): skipped, row in first pass
- `T:native/mub6_smale_sentry_inspector.rs` (49): skipped, row in first pass

## Part findings

1. No new findings: all 26 files were already reviewed.
2. Open gap for a later pass: the A-only lines of `python.rs` and `runtime_adapter.rs` (and, from part_9, of `mub6_tao_chart.rs`, `mub6_zerorel_variety.rs` and `operator_ladder.rs`) have not been read by any pass.
