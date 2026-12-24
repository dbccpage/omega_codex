# atlas/ANA-* inventory — dbccpage/omega_codex @ main

**Pin:** `main` = `abd3e1832081ea790b022d5b080ca07a5a802384` ("housecleaning (#1589)", 2026-12-24T10:41:39Z, via `list_commits`). All directory listings fetched with `ref=refs/heads/main`; sampled-file resource URIs confirm the same SHA. Repo not edited/pushed.
**Method:** GitHub connector `/opt/hatch/bin/github`, `call-read-tool` only, strictly sequential with ~1.2–1.5 s spacing (~54 read calls). No provider 429 / rate-limit response occurred. (One internal detector false-fired on the substring `429` inside a blob SHA in an `ok:true` response; detector was narrowed to structured errors and the run resumed from cache — no rate limit was hit.)
**Goal context (supplied):** per-paper `paper.md` + `paper_claim_ledger.md` mapped to DAG; flat `atlas/ANA-*` layout; PR1590 pilot (not re-verified here — this inventory is main-only).

## Coverage labels

| Scope | Label | Denominator / fence |
|---|---|---|
| `atlas/` top listing | FULL | 46 entries: 43 dirs + 3 files. ANA dirs = **41**; non-ANA dirs `atlas/999_consolidation`, `atlas/documentation` and 3 `atlas/qc_limits*` files excluded from ANA denominators. |
| Each ANA dir, top level only | FULL | **41/41** listings returned (name/type/size/blob SHA per entry). Presence claims below are top-level unless marked nested. |
| Nested `paper.md` / `paper_claim_ledger.md` / `*claim_ledger*` discovery | PARTIAL | `search_code` index only (see §4). Proven incomplete: it omits large top-level files `atlas/ANA-000-ONE-ALEPH/paper.md` (398,314 B), `atlas/ANA-320-FSP/paper.md` (371,627 B), `atlas/ANA-004-WDP/witnessed_difference_programme_claim_ledger.md` (923,020 B). Nested absence is **not** established. |
| Nested canonical pairs found by search | PARTIAL (sizes FULL for 2) | Sizes/blob verified by direct listing for `atlas/ANA-310-MUB6/paper/` and `atlas/ANA-008-PROJ-OBS/110_fiber_descent_and_observational_obstruction/`; other nested hits are path+SHA only, no sizes fetched. |
| Sampled ledger contents | FULL for 4 + 1 stub | `ANA-000`, `ANA-300`, `ANA-200` canonical + `ANA-004` variant (largest ledger in atlas) fetched whole; `ANA-051` stub fetched whole. All other ledgers: presence/size only, contents not read. |
| Blocked | — | Nothing BLOCKED; no 429. |

## 1. Denominators (top level, 41 ANA dirs)

| Measure | Count | Notes |
|---|---:|---|
| ANA dirs | 41 | `atlas/ANA-000-ONE-ALEPH` … `atlas/ANA-999-FRONTIER` |
| `paper.md` present | **14/41** | Exactly the same 14 as ledger (below); no dir has one without the other at top level. |
| `paper_claim_ledger.md` present | **14/41** | Canonical pair = 14/41. |
| `paper_change_log.md` present | 13/41 | 13 of the canonical 14; exception `atlas/ANA-200-SR-GR`. |
| Any top-level `*_claim_ledger.md` (canonical or `<stem>_claim_ledger.md`) | **35/41** dirs, 39 files | 14 canonical + 25 variant files (multi-ledger dirs: `ANA-004` ×2 variant, `ANA-200` canonical + 3 variant). Plus 2 non-`.md`-ledger siblings: `atlas/ANA-301-QM-FROM-CLASSICAL-ACTION/paper_claim_ledger.yaml` (15,015 B) and `atlas/ANA-311-MAJORANA/paper_claim_ledger.snippet.md` (4,959 B) → 41 top-level `*claim_ledger*` files total. |
| Variant-ledger dirs (no canonical pair, stem ledger present) | **21/41** | `ANA-004`, `ANA-080`, `ANA-090`–`ANA-097` (LGGR I–VIII), `ANA-100`–`ANA-110` (CODA). 19/21 have a stem-matching manuscript `<stem>.md`; 2 stem mismatches (§3). |
| No top-level claim ledger of any naming | **6/41** | `ANA-005-SMPLX`, `ANA-006-COGOPS`, `ANA-007-FIN-OBS-CALC`, `ANA-008-PROJ-OBS`, `ANA-310-MUB6`, `ANA-999-FRONTIER` — all containers of numbered subdirs; every one has ≥1 nested `*claim_ledger*` hit in search (§4), and 2 have a nested canonical pair. |
| Canonical `paper.md` sizes | 954 B – 398,314 B; total 1,335,601 B; median 38,969 B | Smallest are stubs (see below), largest `ANA-000`. |
| Canonical `paper_claim_ledger.md` sizes | 354 B – 140,486 B; total 549,884 B; median 26,965 B | Largest `ANA-000`, then `ANA-300` (103,958 B), `ANA-200` (98,186 B). |
| All top-level `*_claim_ledger.md` | 39 files, 1,796,191 B | Dominated by `ANA-004` variant ledger (923,020 B, >50% of bytes). |

**Presence ≠ populated.** `atlas/ANA-051-PFP-SYMGAME/paper.md` (954 B) + `paper_claim_ledger.md` (354 B, blob `f7b39c4a`) was fetched: ledger is a draft registry with a single placeholder row `ANA051-C01` / `_Pending initial claim population._` / `UNRESOLVED`. `atlas/ANA-081-PRIME-ALGOS` is size-parallel (958 B / 356 B) — stub status is *inferred from size only, not fetched*. `atlas/ANA-998-WOLAND-RETINUE` (4,962 B / 2,487 B) is small but not verified as stub.

## 2. Per-directory inventory (top level, FULL 41/41)

Sizes are blob sizes in bytes; `` `xxxxxxxx` `` = first 8 of blob SHA. "Search hits" = `search_code filename:claim_ledger.md path:atlas` hits under that ANA dir at any depth (PARTIAL index, §4; includes the top-level ledger where indexed, plus nested/archive/history copies — **not** a claim or paper count).

| ANA dir | Entries | `paper.md` | `paper_claim_ledger.md` | Naming variants / extras / container contents | Search hits | Class |
|---|---:|---|---|---|---:|---|
| `atlas/ANA-000-ONE-ALEPH` | 13 | 398,314 B `f37c1e8b` | 140,486 B `9e8acea7` | `CONSOLIDATION_LEDGER.md` 12,268 B `5d78733d` | 8 | CANONICAL_PAIR |
| `atlas/ANA-004-WDP` | 27 | — | — | ⚠ no stem manuscript; `wd2_finite_distinction_carriers_and_history_escape_claim_ledger.md` 1,796 B `6185e5b8`<br>`witnessed_difference_programme.md` 1,022,559 B `288207cd` + `witnessed_difference_programme_claim_ledger.md` 923,020 B `34744e3f` | 12 | VARIANT_LEDGER |
| `atlas/ANA-005-LGGR` | 9 | 20,062 B `61212ff6` | 5,297 B `de01ec31` | — | 1 | CANONICAL_PAIR |
| `atlas/ANA-005-SMPLX` | 4 | — | — | 3 subdirs: `000_normal_forms`, `001_simplex_autop`, `002_simplex_cosmos` | 1 | CONTAINER_NO_TOP_LEDGER |
| `atlas/ANA-006-COGOPS` | 6 | — | — | 5 subdirs: `000_relational_reasoning_and_rsi_impossibility`, `001_contextual_prediction_and_self_certification`, `002_institutions_that_can_know`, `003_bell_positive_extensions_and_projection_residuals`, `004_carrier_relative_first_contact` | 3 | CONTAINER_NO_TOP_LEDGER |
| `atlas/ANA-007-FIN-OBS-CALC` | 18 | — | — | 17 subdirs: `000_l1_native_cohomology`, `001_l1_obstruction_framework`, `002_degree_wise_dsl`, `003_from_covering_edge_descent_complexes_to_functorial_presheaves_and_coherence_defects`, `004_reasoning_trace_validation_via_l1_obstruction_geometry`, `005_the_authority_gap`, `007_representation_abundance_is_not_physical_authority`, `008_role_non_impersonation_and_authority_preservation`, `010_operator_lifts_trace_metrics_and_representation_limits`, `011_constraint_level_regulation_via_multi_channel_obstruction_diagnostics`, `012_observer_robust_control_of_obstruction_diagnostics`, `013_operator_proposal_layer_for_finite_l1_obstruction_systems`, `014_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems`, `015_finite_authority_and_non_terminal_computation`, `016_the_anomalon_boundary`, `017_authority_firewall_and_verification_limits`, `080_conditional_density_lift_and_dual_witness_xi_functional` | 16 | CONTAINER_NO_TOP_LEDGER |
| `atlas/ANA-008-PROJ-OBS` | 10 | — | — | 9 subdirs: `000_projection_obstruction`, `020_coordinate_wise_additivity`, `030_m_compatible_gauge_classification`, `040_so_k_invariant_gauge_classification`, `050_vector_and_quantum_observer_geometries`, `060_covering_edge_descent_to_functorial_presheaves`, `070_higher_cell_cochain_projection_and_retraction_dynamics`, `080_certified_adaptive_quantum_dynamics`, `110_fiber_descent_and_observational_obstruction` | 10 | CONTAINER_NO_TOP_LEDGER |
| `atlas/ANA-051-PFP-SYMGAME` | 7 | 954 B `55ad98eb` | 354 B `f7b39c4a` | — | 1 | CANONICAL_PAIR |
| `atlas/ANA-080-DDC` | 9 | — | — | ⚠ no stem manuscript; `dda_trace_calculus_claim_ledger.md` 4,166 B `61ffbce8`<br>candidate manuscript `discrete_deformation_calculus.md` 47,375 B `a94fcd3d` | 1 | VARIANT_LEDGER |
| `atlas/ANA-081-PRIME-ALGOS` | 7 | 958 B `d6c5c314` | 356 B `7a1b05bd` | — | 1 | CANONICAL_PAIR |
| `atlas/ANA-090-LGGR-I` | 20 | — | — | `lggr_i_evaluated_path_kernels.md` 21,540 B `b9811f68` + `lggr_i_evaluated_path_kernels_claim_ledger.md` 16,386 B `c46c3f38` | 1 | VARIANT_LEDGER |
| `atlas/ANA-091-LGGR-II` | 21 | — | — | `lggr_ii_organizational_gluing.md` 16,991 B `c555051e` + `lggr_ii_organizational_gluing_claim_ledger.md` 6,687 B `b4742ce5` | 1 | VARIANT_LEDGER |
| `atlas/ANA-092-LGGR-III` | 20 | — | — | `lggr_iii_epk_gtla_overlay.md` 22,149 B `4f63664f` + `lggr_iii_epk_gtla_overlay_claim_ledger.md` 10,236 B `00552462` | 1 | VARIANT_LEDGER |
| `atlas/ANA-093-LGGR-IV` | 20 | — | — | `lggr_iv_finite_presentations_completion_relative.md` 36,336 B `b9f2a6d2` + `lggr_iv_finite_presentations_completion_relative_claim_ledger.md` 11,187 B `4a9a3128` | 1 | VARIANT_LEDGER |
| `atlas/ANA-094-LGGR-V` | 22 | — | — | `lggr_v_local_green_global_red.md` 37,182 B `9c5342d6` + `lggr_v_local_green_global_red_claim_ledger.md` 23,200 B `704fcf19` | 1 | VARIANT_LEDGER |
| `atlas/ANA-095-LGGR-VI` | 21 | — | — | `lggr_vi_nonlinear_aggregation_and_adjoint_probing.md` 12,335 B `841d4266` + `lggr_vi_nonlinear_aggregation_and_adjoint_probing_claim_ledger.md` 2,740 B `082fb0bf` | 1 | VARIANT_LEDGER |
| `atlas/ANA-096-LGGR-VII` | 8 | — | — | `lggr_vii_projection_residuals_and_witness_composition.md` 17,249 B `136d5187` + `lggr_vii_projection_residuals_and_witness_composition_claim_ledger.md` 4,859 B `02b0dc8a` | 1 | VARIANT_LEDGER |
| `atlas/ANA-097-LGGR-VIII` | 10 | — | — | `lggr_viii_online_streaming_discovery_and_runtime_gluing.md` 26,282 B `5af06dd3` + `lggr_viii_online_streaming_discovery_and_runtime_gluing_claim_ledger.md` 5,561 B `4a8216b4` | 1 | VARIANT_LEDGER |
| `atlas/ANA-098-LGGR-IX` | 4 | 20,621 B `885a302f` | 5,654 B `198bd5cb` | — | 1 | CANONICAL_PAIR |
| `atlas/ANA-100-CODA` | 26 | — | — | `coda.md` 50,805 B `75fac555` + `coda_claim_ledger.md` 20,492 B `bda71c9c` | 1 | VARIANT_LEDGER |
| `atlas/ANA-101-CODA-A` | 23 | — | — | `coda_a.md` 25,187 B `30fec70d` + `coda_a_claim_ledger.md` 7,271 B `83dc2bd6` | 1 | VARIANT_LEDGER |
| `atlas/ANA-102-CODA-Q` | 21 | — | — | `coda_q.md` 19,294 B `f9124dea` + `coda_q_claim_ledger.md` 7,050 B `a844cbd4` | 1 | VARIANT_LEDGER |
| `atlas/ANA-103-CODA-CS-Q` | 22 | — | — | `coda_cs_q_bridge.md` 20,568 B `bc548bb1` + `coda_cs_q_bridge_claim_ledger.md` 7,052 B `6facabcd` | 1 | VARIANT_LEDGER |
| `atlas/ANA-104-CODA-CS` | 20 | — | — | `coda_cs.md` 16,831 B `e5db2bf5` + `coda_cs_claim_ledger.md` 6,702 B `595bec6b` | 1 | VARIANT_LEDGER |
| `atlas/ANA-105-CODA-OR` | 23 | — | — | `coda_or.md` 14,982 B `b80dcc54` + `coda_or_claim_ledger.md` 16,149 B `577b9ddf` | 1 | VARIANT_LEDGER |
| `atlas/ANA-106-CODA-MUR` | 23 | — | — | `coda_mur.md` 22,773 B `a7a19478` + `coda_mur_claim_ledger.md` 13,680 B `5a2cb65f` | 1 | VARIANT_LEDGER |
| `atlas/ANA-107-CODA-FDA` | 22 | — | — | `coda_fda.md` 29,892 B `8595422c` + `coda_fda_claim_ledger.md` 17,965 B `c0e93198` | 1 | VARIANT_LEDGER |
| `atlas/ANA-108-CODA-FOC` | 23 | — | — | `coda_foc.md` 26,314 B `914f1c75` + `coda_foc_claim_ledger.md` 18,021 B `c90976fc` | 1 | VARIANT_LEDGER |
| `atlas/ANA-109-CODA-GTLA` | 21 | — | — | ⚠ no stem manuscript; `coda_gtla_claim_ledger.md` 22,006 B `5f6565ae`<br>candidate manuscript `coda_gtla_monograph.md` 30,660 B `e13086c9` | 1 | VARIANT_LEDGER |
| `atlas/ANA-110-CODA-PRIM-AXIOMATICS` | 17 | — | — | `primitive_axiomatics.md` 146,112 B `3314e0bf` + `primitive_axiomatics_claim_ledger.md` 38,059 B `ba3f9571` | 1 | VARIANT_LEDGER |
| `atlas/ANA-200-SR-GR` | 30 | 94,201 B `d669694c` | 98,186 B `ea4a7626` | `big_bang_and_the_gtoc_universe_claim_ledger.md` 13,383 B `a085596e`<br>`constraint_closure_and_the_l1structure_of_physical_law_claim_ledger.md` 42,373 B `9c8080cd`<br>`constraint_closure_l1_toy_model_claim_ledger.md` 6,266 B `714af275` | 10 | CANONICAL_PAIR |
| `atlas/ANA-300-TFQM` | 19 | 201,309 B `1e2e01ec` | 103,958 B `f316f291` | `paper_math_spine.json` 121,293 B `496efb84`<br>`paper_math_spine.md` 77,911 B `47b9b7b5` | 5 | CANONICAL_PAIR |
| `atlas/ANA-301-QM-FROM-CLASSICAL-ACTION` | 16 | 33,702 B `f141cd42` | 11,114 B `03119c8b` | `paper_claim_ledger.yaml` 15,015 B `ade3c1cb` | 1 | CANONICAL_PAIR |
| `atlas/ANA-302-QM-COMPUTATION` | 6 | 8,859 B `37e57862` | 7,001 B `c9570646` | — | 1 | CANONICAL_PAIR |
| `atlas/ANA-310-MUB6` | 18 | — | — | 11 subdirs: `archive`, `classification`, `evidence`, `implementation`, `literature`, `manuscripts`, `notes`, `paper`, `provenance`, `research`, `verification` | 2 | CONTAINER_NO_TOP_LEDGER |
| `atlas/ANA-311-MAJORANA` | 12 | 38,969 B `21e775b5` | 37,323 B `c42444eb` | `paper_claim_ledger.snippet.md` 4,959 B `7031f6a7` | 1 | CANONICAL_PAIR |
| `atlas/ANA-320-FSP` | 8 | 371,627 B `150f1f32` | 51,766 B `224d8e45` | — | 1 | CANONICAL_PAIR |
| `atlas/ANA-669-CHALMERS` | 13 | 59,086 B `8ab0a762` | 58,937 B `4616a076` | — | 9 | CANONICAL_PAIR |
| `atlas/ANA-670-MARK-TO-COMPUTATION` | 27 | 81,977 B `1f87017a` | 26,965 B `d3082f8c` | `papers/` dir `4abb0a5e`<br>`computation_vision_ledger.json` 68,165 B `ed68719b`<br>`import_ledger.jsonl` 35,974 B `7cad1dd9` | 4 | CANONICAL_PAIR |
| `atlas/ANA-998-WOLAND-RETINUE` | 5 | 4,962 B `0b9606d2` | 2,487 B `c1897cd0` | — | 1 | CANONICAL_PAIR |
| `atlas/ANA-999-FRONTIER` | 2 | — | — | 2 subdirs: `000_general_riemann_hypothesis`, `001_big_thing` | 1 | CONTAINER_NO_TOP_LEDGER |

## 3. Naming-variant patterns

1. **Canonical trio** `paper.md` + `paper_claim_ledger.md` + `paper_change_log.md`: 13 dirs (canonical 14 minus `ANA-200`, which lacks the change log). Extras inside canonical dirs: `ANA-000` also has `CONSOLIDATION_LEDGER.md` (12,268 B); `ANA-300` has `paper_math_spine.md`/`.json`; `ANA-301` has `paper_claim_ledger.yaml` beside the `.md`; `ANA-311` has `paper_claim_ledger.snippet.md`; `ANA-670` has `papers/` subdir + `computation_vision_ledger.json` + `import_ledger.jsonl`; `ANA-310` is *not* canonical at top level — its pair is nested in `paper/` (§4).
2. **Stem pair** `<stem>.md` + `<stem>_claim_ledger.md` (+ usually `<stem>_change_log.md`, and `.tex`/`.pdf` for LGGR/CODA deposits): 19/21 variant dirs. This is the dominant non-canonical pattern (LGGR I–VIII, CODA 100–108/110, WDP main). A rename/copy to canonical names is mechanically well-defined for these *if* one-paper-per-ANA is the intent — but see multi-ledger and deposit-manifest fences below.
3. **Stem mismatches (2):** `atlas/ANA-080-DDC/dda_trace_calculus_claim_ledger.md` (4,166 B) + `dda_trace_calculus_change_log.md`, but manuscript candidate is `discrete_deformation_calculus.md` (47,375 B) — no `dda_trace_calculus.md`. `atlas/ANA-109-CODA-GTLA/coda_gtla_claim_ledger.md` (22,006 B) + `coda_gtla_change_log.md`, manuscript is `coda_gtla_monograph.md` (30,660 B) — no `coda_gtla.md`.
4. **Orphan variant ledgers (no stem manuscript at top level):** `atlas/ANA-004-WDP/wd2_finite_distinction_carriers_and_history_escape_claim_ledger.md` (1,796 B, second ledger beside the 923,020 B main one) and `atlas/ANA-200-SR-GR/constraint_closure_l1_toy_model_claim_ledger.md` (6,266 B, beside canonical + 2 stem-paired variant ledgers). `ANA-200` is the only dir with canonical pair **and** multiple variant ledgers at top level (4 `*_claim_ledger.md` total).
5. **Container pattern (6 dirs):** only `README.md` (except `ANA-999-FRONTIER`, which has no top-level file at all — just `000_general_riemann_hypothesis/` + `001_big_thing/`) plus numbered subpaper subdirs. No single top-level manuscript exists to rename; the paper unit is below ANA level.
6. **Deposit packaging:** LGGR I–VIII / CODA dirs carry `LICENSE`, `MANIFEST.sha256`, `SHA256SUMS`, `zenodo_metadata.json`, `.tex`/`.pdf` alongside the stem pair — renaming the `.md` pair would desync deposit manifests/hashes unless regenerated. (Observation from listing only; manifest contents not read.)

## 4. Nested discovery (PARTIAL — search index, not a census)

`search_code` queries (repo `dbccpage/omega_codex`, `path:atlas`): `filename:paper.md` → 26 hits; `filename:paper_claim_ledger.md` → 25 hits; `filename:claim_ledger.md` → 111 hits (100 + 11 over 2 pages, `incomplete_results:false`). Reconciliation against the FULL top-level listing proves index incompleteness for large files (3 known omissions listed in Coverage), and `filename:` matching also returns e.g. `3_paper.md`, `*_paper.md`, `*_claim_ledger.md.txt` archive copies. Treat every nested count as a lower bound with archive/history contamination.

Established nested facts:

- **Nested canonical pair, sizes verified:** `atlas/ANA-310-MUB6/paper/paper.md` (108,663 B, `398109ec`) + `paper/paper_claim_ledger.md` (75,247 B, `4a4a74a2`) + `paper/paper_change_log.md` (33,429 B). One level down from ANA top; this is MUB6's main pair.
- **Nested canonical pair, sizes verified:** `atlas/ANA-008-PROJ-OBS/110_fiber_descent_and_observational_obstruction/paper.md` (22,460 B, `42aa00c6`) + `paper_claim_ledger.md` (9,944 B, `7e753df4`) + `paper_claim_ledger.canonical_refs.md` (17,297 B) + `paper_change_log.md` (1,600 B). The other 8 PROJ-OBS subdirs have stem-variant ledgers per search (e.g. `000_projection_obstruction/projection_obstruction_claim_ledger.md`, `070_.../claim_ledger.md` *and* `070_.../higher_cell_cochain_projection_and_retraction_dynamics_claim_ledger.md`).
- **Sub-papers inside canonical dirs (path+SHA only):** `ANA-300-TFQM/docs/{dynamics,ana_001_to_double_slit,ana_001_to_finite_qm_wdp,ana_001_to_everettian_qm}/paper{,_claim_ledger}.md` (4 pairs); `ANA-200-SR-GR/docs/two_ships/paper{,_claim_ledger}.md`; `ANA-669-CHALMERS/sources/{gerunds_reunion_astra,qm_path_integral_projection}/paper{,_claim_ledger}.md`; `ANA-670-MARK-TO-COMPUTATION/papers/{from_u0_to_computation,witnessed_difference_erasure}_paper{,_claim_ledger}.md` (stem-prefixed canonical suffix); `ANA-004-WDP/docs/authorization_incompleteness/paper.md` (no paired ledger in hits; nearby `sources/authorization_incompleteness_theory_claim_ledger.md`).
- **Container nested ledgers (search hits):** `ANA-007-FIN-OBS-CALC` 16 hits across its 17 subdirs (incl. 3 `_support/history/previous_claim_ledger.md`); `ANA-008-PROJ-OBS` 10; `ANA-006-COGOPS` 3 (only 2 of 5 subdirs); `ANA-005-SMPLX` 1 (`000_normal_forms/atlas/atlas_claim_ledger.md`); `ANA-310-MUB6` 2 (nested pair + `manuscripts/mub6/mub6_claim_ledger.md`); `ANA-999-FRONTIER` 1 (`000_general_riemann_hypothesis/code/python/rh_claim_ledger.md` — under `code/python/`, not a paper dir).
- **Every ANA dir has ≥1 `*claim_ledger*` hit somewhere** (41/41 by search), and non-ANA `atlas/documentation/anomalon_cosmos/claim_ledger.md` also exists. Bare `claim_ledger.md` (no stem) occurs nested in `ANA-000/levels/mssn/*/`, `ANA-008/070_.../`, `ANA-200/090_.../` + historical copies, `atlas/documentation/anomalon_cosmos/`.

## 5. Sampled claim-ID formats and counts

Counting method (same for all 4): a "first-cell ID row" is a Markdown table row whose first cell contains a backticked/bold ID-like token (first such token taken) (`[A-Z][A-Z0-9]*([-_][A-Z0-9]+)+` or bold `P01`-style). This counts band/planned/crosswalk rows too — it is a *format census*, not a validated claim count. Section breakdowns separate canonical registers from supplements/crosswalks. Contents were read for format/counts only; no claim's truth/status was audited.

### 5.1 `atlas/ANA-000-ONE-ALEPH/paper_claim_ledger.md` — 140,486 B, blob `9e8acea7`, 705 lines

- Title is `# ANA-666 — Unified claim ledger`, not ANA-000: a consolidation of Parts I–III + VI–IX (One, Aleph, Aleph IR, IR/counterexample, Pre-Genesis `ANA-000-PREGEN`, S(n) `ANA-001-SN`, MSS-N `ANA-002-MSSN`, Genesis Atlas `ANA-003-GEN`), explicitly retaining original IDs/status vocabularies with `AuthorityEffect: None` and no promotion by consolidation.
- **196 first-cell ID rows, 191 unique**; the 5 duplicates are exactly the `ANA002-{GRAM,CIRC,HOR,ENDO,BRIDGE}` band rows appearing twice (band table + crosswalk). 359 table rows total (name-index tables of Lean declaration names inflate this).
- ID families by prefix: `IRL-*` 54 (`IRL-M/E/W/A/P4-*`), `GCA-C<1-8>-<01-06>` 48, `ONE-*` 18 (`ONE-SAY-01`…`ONE-GRM-09`, `ONE-EXT-*`, `ONE-C01`–`C05`), `ANA001-*` 18, `ALEPH-C01`–`C14` 14, `DA-01`–`DA-12` 12, `ANA002-*` 10 rows/5 unique, `AIR-C01`–`C09` 9, `ANA000-*` 8 (`ANA000-GND-01`–`04` + band rows), `SG-AIR-01`–`03` 3, plus 2 of the 8 `GCA-C*-*` band rows (counted via secondary tokens `MSS-N`/`GEN-WDP-73` in their first cells; the other 6 band rows contain no ID-like token and are not counted) = 196.
- Format hazards: GCA rows pack ID+status in one cell (`` `GCA-C1-01` (`DERIVED_CONSTRUCTIVE`; …) ``); band rows (`ANA000-GND`, `GCA-C1-*`) are not claims; status vocabularies differ per part (`HOST_CHECKED`, `DERIVED_CONSTRUCTIVE`, `FINITE_CONTROL`, `OPEN`, …). A DAG mapper needs per-part parsers, not one regex.

### 5.2 `atlas/ANA-300-TFQM/paper_claim_ledger.md` — 103,958 B, blob `f316f291`, 231 lines (2nd-largest canonical)

- Cleanest sampled format: Part 1 master table is exactly **`TFQM-01`…`TFQM-86` (86 rows, no duplicates)**, columns `ID | Sec | Tag | Scoped Statement | Lean 4 evidence | Rust/Python evidence | Supplied Terms & Exact Limit`.
- Rest of file is not master claims: Part 2 DAG census 29 ID rows (stage names like `FINITE_QM_CORE`, `L1_TO_L2` — 36-stage census), Part 3 control crosswalk 20 rows covering `QM-207`–`QM-231` (25 IDs compressed via range rows `QM-224`–`QM-225` etc.). Broad total 135 first-cell ID rows, all unique.
- Status tags are compound (`Derived [Lean 4] + Derived [prose]`, `Derived [prose] + Witnessed`, `Supplied / Derived, conditional on`) with a separate `PROVED`/`CHECKED` convention stated for `TFQM-81`–`86`.
- Provenance drift: header `Package Path:` still says `atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/` (pre-flat-layout path) and pins older revisions; the file itself is at the flat path above.

### 5.3 `atlas/ANA-200-SR-GR/paper_claim_ledger.md` — 98,186 B, blob `ea4a7626`, 864 lines (3rd-largest canonical)

- Active manuscript claims are exactly **`P01`–`P29`** (bold first cell, §2, matching the stated "29 numbered claims"), each with a §2.4 statement-level alignment row linking `paper.md#pNN` → Lean declaration → executable evidence. `P01`-style IDs are **not globally unique** — they need the ANA/paper namespace in any DAG.
- Everything else is other registers: §4 migration of earlier ledgers 33 ID rows (legacy `BB-C*`/`BB-U*`, `TFQ-11xx`, `HELL-*`, …), §5 obligations 8 (`O01`–…), §6 verification groups 12 (`V01`–`V11` + floating-point `N01`), §7 source inventory 18 (`S01`–`S18`), §11 `GR090-M1`–`M6` 6. Broad total 106 first-cell ID rows, all unique; only 29 are active claims.
- Status vocabulary is local and defined in-file (`DEFINED/PROVED/IMPORTED/CHECKED/REPORTED/OPEN/REQUIRES_CORRECTION/RETIRED AS STATED`), explicitly not Lean-verification or priority claims. This dir also carries 3 extra variant ledgers at top level (§3.4) whose IDs were not sampled.

### 5.4 `atlas/ANA-004-WDP/witnessed_difference_programme_claim_ledger.md` — 923,020 B, blob `34744e3f`, 1,679 lines (largest ledger in atlas; variant naming)

- Canonical manuscript is `witnessed_difference_programme.md` (1,022,559 B) per ledger header; "this is the only live claim ledger for the consolidated programme", version 2.4.4, dated 2026-10-16.
- **Register count discrepancy:** heading says "Canonical 154-row register" but that section has **159 first-cell ID rows** (`WDP-CH00-N01` … `WDP-CH22-C01`, incl. suffix splits `WDP-CH04-P02b`–`P02f`); the following formalization/reproduction inventory has exactly **154 rows** with the `WDP-` prefix dropped (`CH00-N01` …) and the `P02b`–`f` splits collapsed. Same claims, two ID spellings, two counts, one file — a DAG mapper must normalize prefix+suffix or it will double-count/miss.
- Beyond the register: supplement sections add 74 ID rows (`WDP-RSN-*`, `WDP-TL-*`, etc.) plus 13 spine cross-ref rows (`AC-04-01`–`13`); broad total **400 first-cell ID rows, all unique**; plus a 1,012-row historical claim-occurrence custody crosswalk whose first cells are occurrence keys `path::ID` (e.g. `001_from_primitive_difference_to_cochain_systems/claim_ledger.md::WD0-L1`) referencing pre-flat-layout paths.
- Dangling reference: final section cross-references `../CLAIM_LEDGER.md` (= `atlas/CLAIM_LEDGER.md`), which does **not** exist in the FULL `atlas/` listing at this pin.

### 5.5 Stub sample

`atlas/ANA-051-PFP-SYMGAME/paper_claim_ledger.md` (354 B): single placeholder `ANA051-C01`, status `UNRESOLVED`, `AuthorityEffect: None` — canonical naming with zero populated claims. ID format `ANA051-C01` (no hyphen after ANA) differs from `ANA000-GND-01` / `ANA002-*` styles in §5.1.

## 6. Implications for per-paper `paper.md` + `paper_claim_ledger.md` → DAG (bounded)

1. **Already canonical at ANA top level: 14/41**, of which ≥1 verified stub (`ANA-051`), 1 size-inferred stub (`ANA-081`), and several are multi-paper consolidations/sub-paper hosts (`ANA-000`, `ANA-200`, `ANA-300`, `ANA-669`, `ANA-670`), so "one DAG node per ANA dir" ≠ "one node per paper" even where naming is canonical.
2. **Mechanical rename candidates: 19/41** stem pairs (§3.2), subject to deposit-manifest regeneration (LGGR/CODA) and a decision on retaining stem names as aliases/provenance. 2 stem mismatches (`ANA-080`, `ANA-109`) need a manuscript-identity decision first.
3. **Containers: 6/41** (`ANA-005-SMPLX`, `ANA-006`, `ANA-007`, `ANA-008`, `ANA-310`, `ANA-999`) have no top-level paper unit; their papers/ledgers are nested (counts in §4 are lower bounds). Forcing one `paper.md` at ANA level here would be authorship, not renaming. `ANA-310`/`ANA-008-110` nested pairs could be promoted/linked, but that changes what the ANA node denotes.
4. **Multi-ledger dirs** (`ANA-004` ×2 top + nested, `ANA-200` ×4 top, plus sub-paper pairs in 5 canonical dirs) need an explicit paper-unit definition before DAG mapping; ledger count ≠ paper count in either direction (stubs, supplements, crosswalks, history copies).
5. **ID namespace is heterogeneous and locally scoped**: `TFQM-01`, `P01`, `WDP-CH04-P02b` vs `CH04-P02`, `GCA-C1-01`, `ANA051-C01`, range rows `QM-224`–`QM-225`, band rows, occurrence keys `path::ID`. Global DAG keys need at minimum `(paper path, local ID)` plus normalization rules for prefix-drop/suffix-split/range/band rows; sampled files alone exhibit all five hazards.
6. **Do not use `search_code` as the census** for the migration: it provably omits the largest papers/ledger. A tree listing (as here, top level) or recursive listing per ANA dir is the reliable denominator; recursive nested inventory was out of scope here (PARTIAL, §4) and is the obvious next step for the 6 containers + sub-paper hosts.

## 7. What this does not establish

- Contents/status/truth of any claim except format/count sampling in §5; whether any `paper.md` actually corresponds to its ledger (except headers read in §5); nested completeness below ANA top level; PR1590 pilot state; whether canonical naming is desirable for deposit-packaged dirs. No repo files were created, edited, or pushed.
