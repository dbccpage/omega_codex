# `experiments/swarm3/der10568_unit_catalogue_pilot` — Vector-Store + Woland Pilot on `DER-10568` (`M17`)

This experiment executes a second independent vector-store retrieval, host counterexample replay, Lean `4.33.0` core formalization, pure-`std` zero-float Rust verification, and Woland `Trial` / `self_digestion` operad check on owed node [`der_10568_bulk_registration.md`](file:///c:/Users/a343o/source/repos/omega_codex/dag/derivations/cw_migration/der_10568_bulk_registration.md) (`M17`, `CognitiveWarfare.UnitCatalogue`, status `OWED`) together with cross-pilot evaluation against Pilot 1 (`tfq_2520`).

Everything inside this folder has **`AuthorityEffect: None`**. It does not alter `dag/`, `atlas/`, `lean4/`, `code/rust/`, `experiments/swarm3/tfq2520_vector_pilot/`, or `anomalon/`.

---

## 1. Terms (`holds_on`) & Source Receipts

- **Declared `Terms` for this pilot slice:**
  1. Fixture identity is bounded to [`derivation_unit_catalogue.json`](file:///c:/Users/a343o/source/repos/omega_codex/dag/derivations/cw_migration/source/derivation_unit_catalogue.json) (`3,951,242` bytes, `sha256 = d383e851190f0904dab69d6685054f0191804286e0efb25adec09cb94d646fdb`, `schema_version = "1.1.0"`).
  2. Arithmetic and checksum checks use exact integer types (`Nat`/`Int` in Lean; `usize`/`u64`/`i128` + FIPS 180-4 SHA-256 in pure-`std` Rust), with zero `f32`/`f64` floats and zero `unsafe` blocks.
  3. Lean `4.33.0` declarations keep transitive axiom dependencies inside `{propext, Quot.sound}` (`no axioms` or `[propext]` observed here), with zero `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, `omega`, or `native_decide`.
  4. Retrieved files and `gpt-6.2-astra` outputs carry `AuthorityEffect: None` until checked deterministically on host fixtures.
- **Anchored Sources & Telemetry:**
  - Reused core Lean imports: [`AtlasSpineLinks.lean`](file:///c:/Users/a343o/source/repos/omega_codex/lean4/CognitiveWarfare/AtlasSpineLinks.lean) and [`SyntheticTrials.lean`](file:///c:/Users/a343o/source/repos/omega_codex/lean4/CognitiveWarfare/SyntheticTrials.lean).
  - OpenAI Vector Stores queried: `vs_6afe8c5b70008191b26eb42c46186f49` (`anomalon_vec_store_001`) and `vs_6aff20e304608191aae6483eab1d590b` (`anomalon_vec_store_002`).
  - Astra `gpt-6.2-astra` Responses ID: `resp_0c6df4139fc7c394006aff70f777a487d2b5d5675414d068fd` (`input_tokens=39427`, `output_tokens=1517`, `total_tokens=40944`, `reasoning_tokens=221`).

---

## 2. Retrieved Files & Three Host-Reproduced Counterexamples

Full retrieval metadata (`26` distinct `file_id`s across both vector stores, every entry pinned with `store_id` and `64`-hex `sha256`) is recorded in [`retrieved_files_manifest.json`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/der10568_unit_catalogue_pilot/retrieval/retrieved_files_manifest.json), [`triage_ledger.jsonl`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/der10568_unit_catalogue_pilot/retrieval/triage_ledger.jsonl), and [`astra_response_excerpt.md`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/der10568_unit_catalogue_pilot/retrieval/astra_response_excerpt.md). Promoted records:

| Corpus | `file_id` | Filename | `sha256` (prefix) | Role in Pilot |
|---|---|---|---|---|
| `preexisting_literature` | `file-B3wNimjBXcmFAao6t4ADjZ` | `LIB-020889_geometric_measurements_of.md` | `d7ff509fcad9...` | Transitive `Classical.choice` dependency stratification parallel (`OWE-8032`) |
| `omega_codex` | `file-Cj4uJzue5PokMqHWMWXNYf` | [`der_10568_bulk_registration.md`](file:///c:/Users/a343o/source/repos/omega_codex/dag/derivations/cw_migration/der_10568_bulk_registration.md) | `95ebd9d481a7...` | `M17` / `DER-10568` owed node spec (`OWE-8031..8034`) |
| `omega_codex` | `file-CCp63HfMYqnTixckkHHdcq` | [`PROGRESS.md`](file:///c:/Users/a343o/source/repos/omega_codex/dag/derivations/cw_migration/PROGRESS.md) | `febc7f5f5473...` | Migration status (`Classical.choice` elimination across `1,994` constants) |
| `omega_codex` | `file-RuFRCgPM5xSJwqBmrAAsDw` | [`atlas_claim_ledger.md`](file:///c:/Users/a343o/source/repos/omega_codex/atlas/atlas_claim_ledger.md) | `aa0ff39a5cf4...` | Spine ledger reference (`DER-10535`, `DER-10538`) |
| `omega_codex` | `file-HJBqJGGBuTadsCg3XAnUT2` | [`cw_synthetic_trials.rs`](file:///c:/Users/a343o/source/repos/omega_codex/code/rust/tests/cw_synthetic_trials.rs) | `0d383cee278f...` | Reference pattern for `CW` token/axiom/node-band gates |
| `omega_codex` | `file-1qakCXfcH3nFwye6uTH4vS` | [`source_receipts.md`](file:///c:/Users/a343o/source/repos/omega_codex/dag/derivations/cw_migration/source_receipts.md) | `feaa38b32345...` | Bulk migration source provenance (`M16`–`M35`) |

### Three Host-Reproduced Failures (`catalogue_probe -- round1-naive`, Exit `1`)

1. **Snapshot Member Gap (`NAIVE_LEDGER_ROW_COUNT_MATCH`):** Summing `members` across all `8,526` rows of `derivation_unit_catalogue.json` yields `27,073` unique IDs (`41 AUD + 2 CLAIM + 60 REV + 26,970 SRC`), differing by `36` from the `27,109` active reviewed nodes formalized in `AtlasSpineLinks.lean` (`statusSum = 40781`).
2. **Single-Member `source_group` Asymmetry (`NAIVE_MEMBERS_ONE_IFF_STANDALONE`):** All `3,255` `"standalone"` rows have `members == 1` and `member_ids == [source_group]`, whereas **`259` `"source_group"` rows also have `members == 1`** (`144` identical ID e.g. `SRC-01a18674161a0583`, `115` clause-suffixed ID e.g. `SRC-0fa48488fbcaf872` -> `['SRC-0fa48488fbcaf872-7ce016b5aa07']`).
3. **Empty `graph_links` (`NAIVE_GRAPH_LINKS_POPULATED`):** `0 / 8,526` rows carry `graph_links > 0`.

---

## 3. Verified Formal Artifacts & Reproducible Commands

- **Lean `4.33.0` Core Module:** [`UnitCataloguePilot.lean`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/der10568_unit_catalogue_pilot/lean4/UnitCataloguePilot.lean) (`20` exported theorems; `18` depend on `no axioms`, and `isAllowedMask_join_iff` + `transitiveMask_allowed_iff` depend on `[propext]` only):
  - `signalOfClass_classifySignal`, `classifySignal_signalOfClass`, `class_marginals_eq_header`, `unit_kind_totals_eq_8526`, `member_totals_and_prefix_partition`, `catalogue_vs_atlas_spine_snapshot_gap`, `ledger_and_catalogue_ordering`, `standalone_implies_single_member_and_same_id`, `src01a1_and_src0fa4_valid`, `single_member_not_implies_standalone`, `singleton_and_multi_member_partition`, `sourceType_count_11`, `joinMask_comm`, `joinMask_assoc`, `joinMask_idem`, `isAllowedMask_join_iff`, `choice_or_sorry_contaminates_downstream`, `transitiveMask_allowed_iff`, `cw_m17_and_owe8032_in_band`, and `cw_out_of_band_rejected`.
- **Standalone Zero-Float Pure-`std` Rust Crate:** [`Cargo.toml`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/der10568_unit_catalogue_pilot/rust/Cargo.toml), [`lib.rs`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/der10568_unit_catalogue_pilot/rust/src/lib.rs), [`catalogue_probe.rs`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/der10568_unit_catalogue_pilot/rust/src/bin/catalogue_probe.rs), [`pilot_verification.rs`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/der10568_unit_catalogue_pilot/rust/tests/pilot_verification.rs) (`8/8` tests pass offline, including NIST SHA-256 vectors + pinned catalogue digest, full `2x6` contingency census, 3 counterexamples, mutation negative controls, `136` `CW-M*` node-band audits, `AxiomMask` join-semilattice checks, Lean parser negative control, and live `lake env lean` census on `UnitCataloguePilot.lean`).
- **Woland `Trial` & Cross-Pilot Operad Bundle:** [`trial_receipt.json`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/der10568_unit_catalogue_pilot/operad_bundle/trial_receipt.json), [`witness_record.json`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/der10568_unit_catalogue_pilot/operad_bundle/witness_record.json), [`cross_pilot_witness_record.json`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/der10568_unit_catalogue_pilot/operad_bundle/cross_pilot_witness_record.json), [`combined_corpus_eval.json`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/der10568_unit_catalogue_pilot/operad_bundle/combined_corpus_eval.json), [`candidate_antibody_attachment.json`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/der10568_unit_catalogue_pilot/operad_bundle/candidate_antibody_attachment.json), [`retrieval_provenance.json`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/der10568_unit_catalogue_pilot/operad_bundle/retrieval_provenance.json):
  - Pilot 2 `Trial`: `arm="vector_store_woland_pilot"`, `task="DER-10568"`, `success=true`, `failures_reproduced=3`, `initial_defects=3`, `final_defects=0`, `defect_reduction=3`, `false_alarms=0`, `rounds_executed=2`, `loop_status="CONVERGED"`, `tokens=40944`, `wall_seconds="71.5957362"`, `cost_usd="0.000000"`.
  - Combined 2-Pilot `ArmStats` (`tfq_2520` + `DER-10568`): `trials=2`, `successes=2`, `rate="1"`, `rate_95=["0.342380227506", "1"]`, `total_failures_reproduced=5`, `total_defect_reduction=5`, `total_false_alarms=0`, `mean_tokens="42464"`, `median_wall_seconds="81.69025735"`.
  - Domain operad [`woland-catalogue-header-prose-not-row-invariant.json`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/der10568_unit_catalogue_pilot/operad_bundle/woland-catalogue-header-prose-not-row-invariant.json) (`sha256=5ac687ef4a73c1458c5499ac7cbbd72504d53b11eedc18cf94391cbbae87cb90`): `status="CANDIDATE"`, `reason="SINGLE_RUN_SUPPORT"`, `fires_in=1`, plus `CANDIDATE_ANTIBODY` (`candidate_id="679c53d4c0fc"`, `human_thymus_admitted=false`).
  - Cross-pilot operad [`woland-unverified-source-claim-fails-host-check.json`](file:///c:/Users/a343o/source/repos/omega_codex/experiments/swarm3/der10568_unit_catalogue_pilot/operad_bundle/woland-unverified-source-claim-fails-host-check.json) (`sha256=653a4c57ccf8f54df82e69e5aa907096d5287d07b29566a543bfd7aa0fe32db2`): across the 4-run combined corpus (`combined_corpus_sha256="aa37359e2b0a0a6829a2a9d7434dac59554f298ce8bc2b27fe222c71867bc12f"`), `sd.validate` emits `status="ADMITTED"`, `reason="HOST_REPLAY_CONSISTENT"`, `fires_in=2` (Pilot 1 Run 1 + Pilot 2 Run 1), `counterexamples=[]`, with zero false alarms on either verified Run 2.

### Offline Verification Command (Zero API Keys Required)

```powershell
pwsh -NoProfile -File experiments/swarm3/der10568_unit_catalogue_pilot/harness/verify_pilot.ps1
```

---

## 4. Claim Hygiene Summary

1. **What it supports:** Under the pinned `derivation_unit_catalogue.json` (`3,951,242` bytes, `sha256=d383e851190f...`), `CW-M*` `dag/` files, and explicit integer arithmetic `Terms`, host checks reproduce three naive-assumption failures (`27,073` vs `27,109` snapshot gap, `259` single-member `source_group` rows, and `0 / 8,526` nonzero `graph_links`), `20` Lean `4.33.0` core theorems compile with axioms inside `{propext}` (`0` `Classical.choice` / `sorryAx`), `8/8` zero-float Rust tests pass, `yardstick.summarize` records two clean pilot trials (`failures_reproduced = 5`, `false_alarms = 0`), and `self_digestion.validate` moves cross-pilot `unverified-source-claim-fails-host-check` to `status="ADMITTED"` (`fires_in=2` of `4` runs) while both domain-specific operads remain `CANDIDATE` with zero cross-pilot false alarms.
2. **What it does not support:** It does not prove future generalization on uncollected `omega_codex` nodes, does not discharge `M17`/`DER-10568` or `OWE-8031..8034` inside `lean4/CognitiveWarfare/` or `code/rust/`, does not migrate the `5` `Classical.choice`/`Rat` Lean files tracked under `OWE-8032`, does not resolve upstream `27,073` vs `27,109` source synchronization in `AtlasSpineLinks`, and does not establish API billing ratios while `gpt-6.2-astra` pricing remains unpinned.
3. **The narrowest defensible claim:** Across two independent vector-store + Woland pilots (`tfq_2520` and `DER-10568`), OpenAI retrieval (`43` and `26` logged `file_id`s) + `gpt-6.2-astra` critique paired with pinned Lean `4.33.0` (`{propext, Quot.sound}` only) and zero-float Rust host replay reproduced `5` concrete defects (`2 + 3`), verified `40` core Lean theorems and `16` Rust tests across the two slices (`AuthorityEffect: None`), and produced the first cross-pilot `HOST_REPLAY_CONSISTENT` anti-pattern operad (`woland-unverified-source-claim-fails-host-check`) alongside domain-specific `CANDIDATE` operads.
4. **The next test needed:** Keep `AuthorityEffect: None` for M17 until human review promotes [`CognitiveWarfare.UnitCatalogue`](file:///c:/Users/a343o/source/repos/omega_codex/PLAN.md) into `lean4/CognitiveWarfare/` + `code/rust/`, run a third independent pilot (`M18` or `OWE-8032` `Rat -> Q` port) to test false-alarm stability of `woland-unverified-source-claim-fails-host-check`, and pin `gpt-6.2-astra` token pricing in `anomalon` before measuring cost per reproduced failure.
