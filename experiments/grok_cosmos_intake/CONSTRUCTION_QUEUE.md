# Construction queue

Assembly tasks come first. Extensions come after. Nothing in this queue was executed. Historical checks are names found in the ledger and the README. They were not rerun.

## Assembly

### A1. Keep the two scope statements

Reuse `atlas/papers/000_anomalon_cosmos/README.md` and `CLAIM_LEDGER.md`. The obstruction is that the ledger header stops at `ANA-004` while the README reading path includes `ANA-005-LGGR` and `ANA-006-COGOPS`. The smallest connection is a builder note that quotes both sentences and does not rewrite either file. Check by reading `CLAIM_LEDGER.md` lines 1–5 beside `README.md` line 5. This lets a builder start from the README without pretending the ledger already maps levels 5 and 6.

### A2. First witness: the pre-genesis pair

Reuse `PreGenesisOwe05Bridge` and `engine_wdp` `pregenesis_owe05_slice`, as named by `CLAIM_LEDGER.md` `AC-00-04`. The obstruction is `OWE-05`: raw `<>` does not supply the carrier. The smallest connection is the existing pair `x = ("<>", Bool, id)` and `y = ("<>", Unit, const false)`, which share the mark and split the answer. Check by the historical test name `pregenesis_running_pair_x_vs_y_shares_report_but_splits_answer`. Do not rerun it in intake. This enables the same pair at `ANA-001`.

### A3. Do not identify S(n) with MSS-N

Reuse `ANA-001-SN` and `GenesisAtlas.Ch03` names `mss2_ne_s2_base`, `table_ne_base_stage_zero`, and `no_alphabet_matches_stages_one_two`. The obstruction is the refuted claim `MSS-2 = S(2)`. The smallest connection is to call the two programmes neighbors. Check by the ledger row `AC-02-01`, which also says the Rust mirror is missing. This enables horizon work in `ANA-002` without a false stage identification.

### A4. Anchor the WDP report before any grant

Reuse `engine_wdp::question_preserving_encoding` and `engine_wdp::genesis_report_runtime`, named on `AC-04-11`, and the four-step card at `ANA-004-WDP/README.md` lines 234–238. The obstruction is an unanchored `C^1` collision: `f_x = [0,0,0]` and `f_y = [1,1,1]` share differences and split `value_at_zero`. The smallest connection is to require the `C^0` anchor `f(0)` the README already states, then call `solve_observer_descent` (`presheaf.rs:107`). Check by the historical test `wdp_discriminating_e2e`, which the ledger says was run and which this intake did not run. Do not use Profile B or `evaluate_wdp_functionals`; that binary is not in live `code/rust/wdp/Cargo.toml`. This enables the `Layer8Fda` refusal in A5.

### A5. Call the existing authority refusal

Reuse `engine_wdp::coda::layer8_fda::Layer8Fda`. The obstruction is `EXTERNAL_GRANT_VERIFIER_UNAVAILABLE` and open `GEN-WDP-O01` through `GEN-WDP-O05`. The smallest connection is the existing route to `RouteClosedResidual` when no verified grant is present. Check by the historical test `explicit_refusals_der52_three_window_frustration_and_external_grant`. This enables a builder to stop at a recorded refusal instead of inventing an issuer.

### A6. Leave the DDC contract on F2

Reuse `code/rust/wdp/ddc/agent_contract.rs` and `code/rust/core/types/ddc_op.rs`. The obstruction is that the contract checks F2 packets and the letters `E, R, I, M, T`, while the alphabet also contains `C`, `Λ`, and `D`. The smallest connection is to keep the refusal of any other `coefficient_ring`. Check by reading the header at lines 1–6 and the refusal near line 236. Widening the contract is not an assembly step. This keeps `engine_wdp` on the verifier it already has.

### A7. Cite both graphs

Reuse `dag/derivation_dag.json`, `dag/taxonomy/summary.json`, and `dag/codex_spine.json`. The obstruction is the count split: 4802 nodes and 11231 edges in the DAG and the taxonomy summary, against 3401 spine assignments. The spine basis says the 2026-11-12 sort did not re-review theorems. The smallest connection is to print both counts in the builder's note. Check by parsing the three JSON documents again. This keeps navigation honest.

### A8. Keep the twin crates distinct

Reuse `omega_ooutwire_primitives` and `engine_wire_primitives` as `code/rust/wdp/Cargo.toml` already depends on both. The obstruction is that their `Event` types are different nominal types, so one cannot be passed where the other is required. The smallest connection is to leave both imports. Check by the inventory's statement at `ESTATE_INVENTORY.md` in the twin-crate section, which was measured at an older commit and still matches the current Cargo dependencies that were read. This keeps `genesis_construction` on the crate boundary it already has.

### A9. Cargo registration is explicit

Reuse `code/rust/wdp/Cargo.toml`, read through line 152. `autobins`, `autoexamples`, and `autotests` are false. The lib path is `lib.rs`. Registered bins: `obl04_correspondence`, `coda_cli`, `dda_gate`, `ddc_parse`, `genesis_extension`, `operad_mcp`, `wdp_guarded_history`, `wdp_guarded_search`. Registered tests: `test_finite_routing`, `test_question_preserving_encoding`, `wdp_discriminating_e2e`, `reconstruction_certificate_guard`. The obstruction is that a filename under `tests/` is not evidence that Cargo runs it. The smallest connection is to read those tables before running anything. Lake registration is the same kind of fact: `fm/lean/lakefile.toml` lines 637–639 are `[[lean_lib]]` name `AnomalonCosmos` inside package `Eschaton`, and that name is not in `defaultTargets` on line 3. The repo-root `lakefile.toml` lines 1737–1740 repeat the library under package `omega_codex`. There is no Lake package named `AnomalonCosmos`. This intake did not run Cargo or Lake. This tells the builder which targets are registered data.

### A10. First-hour sequence

1. Read `README.md` sections 1, 3, and 4.
2. Read `CLAIM_LEDGER.md` rows `AC-00-01` through `AC-00-04` and `AC-04-10` through `AC-04-11`, and keep the header's narrower scope.
3. Open `code/rust/wdp/Cargo.toml` and confirm `engine_wdp` does not autodiscover tests.
4. Trace one `(x, y)` pair from the mark to the anchored cochain using the README table.
5. Stop at `OWE-05` and at `Layer8Fda`. Do not implement either gap.

## Extensions

These are not the first hour.

### E1. Ledger rows for ANA-005 and ANA-006

The README already places LGGR and cognitive operations on the path. The ledger does not. Adding rows would be a later edit of `CLAIM_LEDGER.md`, which this intake does not make. Keep the volume-count mismatch: the LGGR README table is I–VII, line 75 says six deposit directories, and the parent index lines 94 and 119 say I–VIII. Do not wire `omega_epk` at `omega_engine/crates_rs/omega_local_green_global_red_lggr`; that path is absent. The on-disk crate is `code/rust/lggr` package `lggr_derivations`. The parent README records a historical `selectors.rs:2` build error. That note was not rechecked by compiling. A frozen `reading_edition.json` predates the current `ANA-006` paper. Navigation edits do not recertify those archives. `ANA-006-COGOPS/README.md` lines 42 and 50 name `cargo test -p inquiry-boundary` and also say the checks can compile with `rustc` and the standard library. `code/rust/cognitive_warfare/Cargo.toml` depends on more than the standard library. Those commands were not rerun.

### E2. OWE-05 license

A source-justified license for an occurrence, or a verified pair of models with the same receipt trace and different occurrence verdicts, is the open programme in `dag/derivations/owe_05_occurrence_license/README.md`. Closing it is not an assembly step.

### E3. Provider mix for MUB

`run_swarm.py` seats are OpenAI `gpt-6.2-astra`, Fugu Ultra v2.0, Groq, OpenRouter DeepSeek, OpenRouter Sonnet, Anthropic Sonnet, NVIDIA Kimi, and NVIDIA Nemotron. It has no Gemini seat, no `gemini-4-hydrogen` seat, and no `fugu-max` seat. It does not write a price, so a zero-price OpenRouter model is not established from that file. `experiments/anomalon/README.md` line 32 names a different opposition panel that mentions `fugu-max` and an OpenRouter free Nemotron id. That sentence is not this runner. Adding the missing mix would be new runner code. This intake does not add it.

### E4. Non-F2 DDC carriers

A contract for rings other than F2, or for the alphabet letters the agent contract does not activate, is a new verifier. The current refusal is the live behavior.

### E5. Spine and DAG reconciliation

Explaining which 1401 DAG nodes lack a spine assignment would be a later audit. The counts stay side by side until that audit exists.

### E6. Institutional and swarm join

`ANA-006` holds cognitive operations and institutional material as a merged library. `experiments/anomalon` is a cited companion runtime. Joining them into one running system is a proposed connection, not an existing derivation.
