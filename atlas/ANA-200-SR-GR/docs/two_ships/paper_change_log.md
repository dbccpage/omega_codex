# Paper Change Log — `012_gr_sr_gm_bell_aleph_one`

**AuthorityEffect:** None.

## 2026-12-18

- Created directory structure under `experiments/012_gr_sr_gm_bell_aleph_one/`:
  - `code/` (`Cargo.toml`, `src/lib.rs`) — dependency-free (`std` only) Rust crate implementing exact rational arithmetic (`Rat`) and finite algebraic verifiers.
  - `code/tests/` (`paper_claims.rs`) — expanded from `7` to `14` integration tests passing via `cargo test --offline` (`0` failed, `0` warnings).
  - `lean/` (`Paper012Claims.lean`, PascalCase) — expanded from `8` to `26` theorems (`import Init` only, Lean `4.33.0`, exit `0`, zero warnings/errors, zero `sorry`/`admit`/custom axioms).
- Fixed two bugs caught by the initial Rust test run:
  - Replaced derived lexicographic `Ord`/`PartialOrd` on `Rat` with exact cross-multiplication (`self.num * other.den` vs `other.num * self.den`).
  - Corrected the `OP-06` origin-gauge formula from `b_{ij} + a_j h_j - a_i h_i` (from the Nemotron output, which broke `S_{ij}` invariance for `a_i != a_j`) to the normalized gauge shift `b_{ij} + a_j (u_j - u_i)` (`u_i = h_i / a_i`).
- Integrated [nemotron_ultra_output.md](../nvidia/nemotron_ultra_output.md) via [docs/nemotron_ultra_op35_op10_receipt.md](docs/nemotron_ultra_op35_op10_receipt.md) (response ID `chatcmpl-dc6c9312-bd0c-4f1c-ba09-62044b574a87`, `Finish reason: stop`, `179.1s`).
- Renamed and moved `experiments/fugu/kimi` files to `experiments/nvidia` via `git mv`.
- Completed all `6/6` live free-model stages (`OR-NEMOTRON-ULTRA`, `cost: 0`, `Finish reason: stop`, `SSE done: True`) in [toe_stages_1_6_live.md](../nvidia/toe_stages_1_6_live.md):
  - Prompt `1` (`146,959` chars): `gen-1797644833-HzB3J5Xf5cMpONNb3OmV` (`253.4s`)
  - Prompt `2` (`146,273` chars): `gen-1797645576-LumtepHgl15dNdb5vxpY` (`90.1s`)
  - Prompt `3` (`150,214` chars, chained): `gen-1797645666-HXNQHjEvNivLIKPMbvRY` (`420.5s`)
  - Prompt `4` (`155,981` chars, chained): `gen-1797646086-TxTtlRM5fxKgolUPIWRh` (`168.8s`)
  - Prompt `5` (`163,244` chars, chained): `gen-1797646255-QYhP4fQXHbpOQJGoReHR` (`192.6s`)
  - Prompt `6` (`243,665` chars, chained): `gen-1797645086-PQKJB9EDCRyLuGLrghjn` (`336.4s`)
- Re-verified `--resume` after fixing `load_completed_sections()` in `experiments/nvidia/nvidia.py` to split only on runner-written section headers (ignoring `## ` headings inside model response bodies).
- Audited Stage 6 against `paper.md` in [docs/stage6_audit_20261218.md](docs/stage6_audit_20261218.md) and updated `experiments/nvidia/prompts.md` Stage 7 to list free NVIDIA `KIMI-PRO` ahead of paid OpenRouter models (`OR-DEEPSEEK-1214`, `OR-DEEPSEEK-1017`, `OR-HY4-FLASH`).
- Relocated `two_ships_one_comparison_v000.md` and `projection_obstruction_research_v00{0,1,3}.md` into [docs/historical_archive_KEEP/](docs/historical_archive_KEEP/) via `git mv` and updated `experiments/nvidia/prompts.md` Prompt 6 context paths.
- Updated [paper.md](paper.md) `# 4. Next five research targets` with `Status & Integration (2026-12-18)` blocks for `OP-3.5` and `OP-06`–`OP-10`, and appended `# 5. Cross-Document Reconciliation, Audit Corrections, and Machine-Check Index (2026-12-18)` (`S6-01`–`S6-05`).
- Synchronized [paper_claim_ledger.md](paper_claim_ledger.md) to match all `14` Rust tests, `26` Lean 4 theorems, `A-01`–`A-30`, `OP-3.5` & `OP-06`–`OP-10`, `S6-01`–`S6-05`, and `CR-01`–`CR-20`.
- Verification commands executed:
  - `cargo test --offline --manifest-path c:\Users\a343o\source\repos\omega_codex_1\experiments\012_gr_sr_gm_bell_aleph_one\code\Cargo.toml` → `14 passed; 0 failed`.
  - `lean c:\Users\a343o\source\repos\omega_codex_1\experiments\012_gr_sr_gm_bell_aleph_one\lean\Paper012Claims.lean` → exit `0`.
- Audited Stages `2–5` line-by-line against `paper.md` in [docs/stages_2_5_audit_20261218.md](docs/stages_2_5_audit_20261218.md): caught `OP-07` rounding & `cos θ ≠ 0` condition, `OP-08` invalid `3π/4 ≠ 2π` circle-angle argument & unproved minimality, `OP-09` `2ε` vs `4ε` per-point drift bound (with explicit false-positive counterexample) & wrapped-phase omission, and `OP-10` false `Δτ = 0` claim (`τ_β > τ_α` for all finite `T > π/2`) & under-specified spin-`1/2` geometric phase.
- Executed Stage `7` with `OR-DEEPSEEK-1214` (`gen-1797647307-2ywaOpWlZYQniBiEQqoz`, `65.6s`, `cost: $0.00686145`, `Completed: 7/7` in [toe_stage7_deepseek_1214.md](../nvidia/toe_stage7_deepseek_1214.md)) and audited it in [docs/stage7_deepseek_audit_20261218.md](docs/stage7_deepseek_audit_20261218.md) (`PASS` with 2 minor caveats). Note: `KIMI-PRO` timed out (`504 Gateway Timeout`, `5m3s`) due to NVIDIA Integrate load.
- Added `iabs`, `drift_counterexample`, and `op09_per_point_drift_bound_exact` to [lean/Paper012Claims.lean](lean/Paper012Claims.lean) (`28` theorems total).

## 2026-12-25 — RN-025–RN-029 registration

- Added `paper.md` §6 and `paper_claim_ledger.md` §5 registering research
  nuggets RN-025–RN-029 at earned evidence levels. No existing claim was
  changed, weakened, or deleted.
- RN-025: abstract incomparability witness is owned by
  `Aleph.Counterexamples.p4_three_history_clock_spin_underdetermination`;
  the physical reading is registered separately as ASSUMED context.
- RN-026: registered CONDITIONAL on the semiclassical propagator
  factorization, priced verbatim as its sole Term in §6.2.
- RN-027 / RN-028: owners located (`Aleph.TwoShipMemory.Q8`,
  `Aleph.IndependentComparison`, Python replay
  `atlas/ANA-300-TFQM/docs/ir/check_two_ship_memory.py`) — the RN-028
  verification, previously only *reported*, was re-run in this pass.
- RN-029: registered OPEN in the ANA-300 claim ledger (Part 4 register).
- Verification executed in this pass (Lean `4.35.0`, pinned):
  `lake build TwoShipMemorySource IndependentComparison` exit `0`;
  `lake build Aleph.Counterexamples` exit `0`; targeted `#print axioms`
  audit over the twelve cited declarations — all footprints within
  `{propext, Quot.sound, Classical.choice}`, no `sorryAx`
  (`joint_counts` carries `Classical.choice`; the other cited TwoShipMemory
  theorems are `[propext]` or `[propext, Quot.sound]`).
  Python replay exit `0` (joint `3,5,8,8`; per-ship `8,8`; sign collision;
  `0/16` homomorphic sections).
