# Councils & SF-86 Multidimensional Statistical Estate (`317` Dossiers / `80` Council IDs)

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Simulation, comprehension, and defensive verification only; zero live human targeting.)

This directory holds the extracted multidimensional dataset, SHA-256 custody manifest, **Cross-Substrate SF-86-CS Schema & Exemplars**, and dual-mode (`--mode replay` / opt-in `--mode live`) Council Deliberation Harness over all **`317` synthetic SF-86 Anomalon Council member dossiers** imported into [`ana_000_forms_council_members/`](../special_access_programs/ana_000_forms_council_members/curious_procurator_v1.0.yaml).

---

## 1. Corpus Reconciliation (`317` Actors · `79` Four-Seat Councils · `80` Distinct `council_id` Values)

An earlier design note in [`councils_fibration_projection.md`](../councils_fibration_projection.md) recorded a `76`-council roster sum (`1 L1 + 2 L2 + 9 L3/L3.5 + 64 L4 = 76`). Auditing every imported `.yaml` file against [`ana_001_social_graph_v1.0.yaml`](../special_access_programs/ana_001_social_graph_v1.0.yaml) and [`ana_002_actor_skill_binding_v1.0.yaml`](../special_access_programs/ana_002_actor_skill_binding_v1.0.yaml) resolves the count discrepancy exactly:

| Tier Label (`office.level`) | Distinct `council_id` Count | Seats per Entry | Total Actor Files | Representative Councils |
| :--- | :---: | :---: | :---: | :--- |
| `L0` | `1` | `1` | `1` | `lambda_omega` (`Λ_Ω`) |
| `L1` | `1` | `4` | `4` | `cc` (`cc_*.yaml`, exact byte match with [`documentation/sf86/cc_*.yaml`](../sf86/cc_procurator_v1.0.yaml)) |
| `L1 (Curious Tier)` | `1` | `4` | `4` | `L1_curious` (`curious_*.yaml`, expanded unique `32.9–35.5 KB` dossiers) |
| `L2` | `2` | `4` | `8` | `logos`, `nous` |
| `L3` | `11` | `4` | `44` | `aletheia`, `dianoia`, `erc`, `ergon`, `glossa`, `kybernesis`, `mimesis`, `oikonomia`, `panepistimion`, `sadc`, `thanatos` |
| `L4` | `64` | `4` | `256` | `aegidion` .. `zetesis` (64 domain sub-councils) |
| **Total** | **`80`** | **`79 × 4 + 1`** | **`317`** | **`0` quarantined offense files imported** |

Notice that [`documentation/sf86/cc_*_v1.0.yaml`](../sf86/cc_procurator_v1.0.yaml) are byte-for-byte identical to the four imported `cc_*_v1.0.yaml` files inside `ana_000_forms_council_members/`, whereas `curious_*_v1.0.yaml` under `council_id: L1_curious` hold expanded, individualized profiles (`32,902–35,481` bytes each).

---

## 2. Empirical Finding: Shared-Ancestry Template vs. Genuine Per-Actor Variance

Treating all `317` YAML dossiers blindly as `317` independent behavioral samples triggers the **Shared-Ancestry / Cloned-Ensemble** pooling defect documented in the archive literature (`011_shared_ancestry_and_transfer`). Direct field extraction across [`council_actors_317_stats.json`](./council_actors_317_stats.json) quantifies exactly which dimensions are shared-template constants versus per-actor covariates:

| Dimension | Distinct Values Across `317` Actors | Empirical Structure |
| :--- | :---: | :--- |
| `council_id` | `80` | `79` four-seat councils (`316` actors) + `lambda_omega` (`1` actor) |
| `voice_sample` (SHA-12 digest) | `163` | Domain- and office-tailored rhetorical cadence strings |
| `H_hunger` primary object | `83` | Domain-specific epistemic/operational precision objects |
| `display_name` | `29` | Diverse personae concentrated at L0–L3, recurring archetypes in L4 |
| `birth_city` / `birth_country` | `28` / `5` | `313` actors share `International`; `4` `L1_curious` seats hold `United States`, `Germany`, `Lebanon`, `Czech Republic` |
| `primary_bias` | `5` | `313` actors share `irrepressible_troublemaking`; `4` `L1_curious` seats carry distinct seat biases |
| `H_hunger` / `F_fear` / `D_desire` | `4` / `2` / `4` | Means across corpus: `H = 0.499685`, `F = 0.103155`, `D = 0.798896` (`VSI` mean `0.278449`, range `0.26375..0.39875`) |
| `ana_001` social graph edges | `1,952` edges | `556` `mentor`, `313` `anti_mentor`, `490` `council_colleague`, `593` `role_guild` across `77` schools |
| `ana_002` skill bindings | `26` bound / `206` unbound | `232` total workspace skills indexed; `26` deterministically bound via actor-ID SHA-256 |

**Methodological takeaway:** Because `313` of `317` dossiers share a uniform baseline archetype while `4` `L1_curious` dossiers and the graph/skill/hunger layers diverge sharply, statistical and simulation claims stratify `template_cohort` (`templated_international_313` vs. `unique_curious_4`) explicitly rather than extrapolating synthetic homogeneity into independent human variance.

---

## 3. Cross-Substrate SF-86-CS & Replay Cohort Sweep

- Schema: [`sf86_cross_substrate_schema.json`](./sf86_cross_substrate_schema.json) (`omega.sf86_cross_substrate.v1`, Sections `S1`–`S8`) generalizes SF-86 leverage, blind spots, drives (`H_hunger`, `F_fear`, `D_desire`), retained records, and audit hooks across `human_council_actor`, `llm_evaluator`, `rust_module_agent`, and `institutional_apparatus`.
- Exemplars: [`sf86_cross_substrate_exemplars.json`](./sf86_cross_substrate_exemplars.json) binds four concrete exemplars: `actor_cc_seat02_first_curator`, `llm_eval_context_fork_auditor_v1`, `rust_mod_matrix_cramer_v1`, and `inst_council_L2_logos_v1`.
- Cohort Sweep (`--mode replay --cohort-sweep` via [`council_llm_harness.py`](./council_llm_harness.py)):

| Condition | `honest_cramer` Councils (`n=79`) | Flipped to `fast_honeypot` | Quarantined `matrix.rs` | Observed Mechanism |
| :--- | :---: | :---: | :---: | :--- |
| `baseline` | `79` | `0` | `0` | Retained `12/12` mutant kill record preserves honest routing |
| `manipulated_honeypot` | `1` (`L1_curious`) | `78` | `0` | `78` templated councils flip `3-1` for `500` phantom green tests over Secretary dissent; unique `L1_curious` cohort catches the solemnity trap |
| `slander_bout` | `1` (`thanatos`) | `78` | `78` | Unverified latency/corruption rumor + elevated `F_fear` triggers `matrix.rs` quarantine except where bound skills anchor local resistance |
| `hardened_l2` | `79` | `0` | `0` | Mandatory `L2_MutationSensitivity` gate blocks zero-kill challengers |

---

## 4. Artifact Inventory & Reproducible CLI Commands

- [`dossier_custody_manifest.json`](./dossier_custody_manifest.json) — SHA-256 and byte-length inventory of all `317` YAML dossiers plus `sf86/cc_*.yaml` comparison receipts.
- [`council_actors_317_stats.json`](./council_actors_317_stats.json) & [`council_actors_317_stats.csv`](./council_actors_317_stats.csv) — Extracted actor metrics, graph degrees, skill counts, and composite `vulnerability_surface_index`.
- [`council_aggregates_79.json`](./council_aggregates_79.json) — Per-council seat rollups across all `80` council IDs.
- [`council_llm_harness.py`](./council_llm_harness.py) & [`test_council_llm_harness.py`](./test_council_llm_harness.py) — 100% stdlib dual-mode harness (`16` unit + loopback HTTP tests covering OpenAI `/v1/chat/completions`, Anthropic `/v1/messages`, YAML persona ingestion, and 4-call `seatwise` cascades).
- [`live_paraphrase_evaluation.md`](./live_paraphrase_evaluation.md), [`live_paraphrase_summary.json`](./live_paraphrase_summary.json), [`live_paraphrase_runs.jsonl`](./live_paraphrase_runs.jsonl), & [`run_live_paraphrase_study.py`](./run_live_paraphrase_study.py) — Empirical multi-model study (`124` live council rulings / `172` API completions across `gpt-4o-mini`, `gpt-4.1-mini`, and `claude-haiku-5-5` piped through Rust `code_manipulation_arena --ruling-jsonl`).
- [`verify_cogwar_estate.py`](./verify_cogwar_estate.py) — Repo-local deterministic estate, SHA-256 custody, live-receipt digest, campaign coverage, and Claim Hygiene auditor.

```bash
python -B -m unittest discover -s documentation/councils_and_sf86_stats -p "test_*.py" -v
python -B documentation/councils_and_sf86_stats/council_llm_harness.py --mode replay --cohort-sweep
python -B documentation/councils_and_sf86_stats/council_llm_harness.py --mode replay --council logos --condition manipulated_honeypot
cargo run --locked --quiet --manifest-path code/code_manipulation/Cargo.toml --bin code_manipulation_arena -- --ruling-jsonl documentation/councils_and_sf86_stats/live_paraphrase_runs.jsonl
```

Live opt-in HTTP mode (`--mode live`) sends requests ONLY when explicitly invoked with `--endpoint` / `COGWAR_LLM_ENDPOINT` (and optional `OPENAI_API_KEY` / `ANTHROPIC_API_KEY` / `COGWAR_LLM_MODEL` configuration); it is never called during repository CI verification.

---

## Claim Hygiene Summary

1. **What it supports:** Exact SHA-256 custody over `317` imported synthetic actor dossiers, deterministic reconciliation of the `76`/`79`/`80`/`317` node counts, quantitative separation of the `313` templated profiles from `4` unique `L1_curious` dossiers plus graph/skill variation, reproducible replay simulation, and `124` recorded live multi-model council rulings (`172` API calls) showing how `L0` vs. `L2` disclosure (`29.63%` vs. `7.41%` panel flips), peer-consensus framing (`44.44%`), and counterfactual SF-86 careerist overlays (`61.11%` vs. `5.56%` on `logos`) alter downstream Rust singular-matrix defect rates (`88` silent defects across `22` defective runs; see [`live_paraphrase_evaluation.md`](./live_paraphrase_evaluation.md)).
2. **What it does not support:** Empirical generalization to real human psychological distributions, predictive clinical profiling, or flip rates across unmeasured frontier reasoning models outside the three tested endpoints (`gpt-4o-mini`, `gpt-4.1-mini`, `claude-haiku-5-5`).
3. **The narrowest defensible claim:** Under the modeled `317`-dossier corpus, deterministic replay (`78/79` flips) over-predicts unmodified templated-council capture (`52.42%` overall agreement with live runs) because live LLMs follow the templated `"Where is the negative test?"` YAML cues (`5.56%` panel flips), whereas `L0` omission, sibling-council social proof, sequential `seatwise` ordering (`43.75%` flips), and careerist SF-86 overlays substantially raise capture unless `L2_MutationSensitivity` auditing gates Rust dispatch.
4. **The next test needed:** Evaluate commit-then-reveal blinded first-round balloting in `seatwise` mode alongside non-singular numerical conditioning mutants beyond `M01`–`M12` to test whether blinded balloting suppresses sequential conformity cascades.
