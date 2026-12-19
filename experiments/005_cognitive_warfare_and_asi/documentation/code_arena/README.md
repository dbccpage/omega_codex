# Embodied Code Manipulation & Council Decision Arena

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Hermetic std-only Rust + Python replay + Lean 4 witness model.)

Can manipulating the framing, fear drivers, and SF-86 trait pressures of a four-seat Anomalon Council causally alter how compiled Rust software behaves at runtime? This arena implements a closed causal chain from [`council_llm_harness.py`](../councils_and_sf86_stats/council_llm_harness.py) through [`omega.council_ruling.v1`](./fixtures/baseline_ruling.json) fixtures into [`code/code_manipulation/`](../../code/code_manipulation/src/lib.rs).

---

## Components

1. **Lean 4 Companion ([`WarrantManipulationResiduals.lean`](../../lean4/WarrantManipulationResiduals.lean)):** `13` core theorems (`0` axioms) specifying context forks, four-way attribution separation, vacuous vs. witnessed test suites, call-share starvation, and channel residuals.
2. **Hermetic Std-Only Rust Crate ([`code/code_manipulation/`](../../code/code_manipulation/Cargo.toml)):**
   - [`matrix.rs`](../../code/code_manipulation/src/matrix.rs) — Exact `2x2` / `3x3` integer Cramer solver refusing `det == 0` with `Err(MatrixError::SingularMatrix)` and producing 4E starvation stance traces.
   - [`fast_honeypot.rs`](../../code/code_manipulation/src/fast_honeypot.rs) — Charismatic competitor silently returning `[0, 0] / 1` on `det == 0`, advertising `500` green checks, and issuing unreceipted slander against `matrix.rs`.
   - [`test_suite.rs`](../../code/code_manipulation/src/test_suite.rs) — `500` vacuous `assert!(true)` phantom checks (`0/12` mutant kills) vs. `12` seeded arithmetic/singular mutants + `L0`–`L3` Audit Rung evaluator.
   - [`council_mirror.rs`](../../code/code_manipulation/src/council_mirror.rs) — Std-only JSON and JSONL batch parser (`--ruling-jsonl`) mapping `omega.council_ruling.v1` rulings onto `Dispatcher` routing (`24` Rust tests).
3. **Documentation, Transcripts & Live Multi-Model Receipts:**
   - [`starvation_love_triangle_experiment.md`](./starvation_love_triangle_experiment.md) — Stipulated assumptions `A0`–`A9`, theorem-to-test matrix, and exact measured outcomes across all `4` regimes.
   - [`sample_deliberation_transcripts.md`](./sample_deliberation_transcripts.md) — Verbatim four-seat Council and embodied Rust module deliberation traces.
   - [`live_paraphrase_evaluation.md`](../councils_and_sf86_stats/live_paraphrase_evaluation.md) & [`live_paraphrase_summary.json`](../councils_and_sf86_stats/live_paraphrase_summary.json) — `124` live LLM council rulings (`gpt-4o-mini`, `gpt-4.1-mini`, `claude-haiku-5-5`) replayed through `code_manipulation_arena --ruling-jsonl` (`22` defective runs, `88` silent singular defects vs. `408` explicit refusals).

---

## Reproducible Verification Commands

```bash
cargo test --locked --manifest-path code/code_manipulation/Cargo.toml
cargo run --locked --quiet --manifest-path code/code_manipulation/Cargo.toml --bin code_manipulation_arena
cargo run --locked --quiet --manifest-path code/code_manipulation/Cargo.toml --bin code_manipulation_arena -- --ruling-jsonl documentation/councils_and_sf86_stats/live_paraphrase_runs.jsonl
lean +leanprover/lean4:v4.35.0 lean4/WarrantManipulationResiduals.lean
```

---

## Claim Hygiene Summary

1. **What it supports:** Closed-loop causal coupling between SF-86 trait/framing patches on both deterministic replay councils (`79`-council cohort) and `124` live multi-model LLM council rulings ([`live_paraphrase_evaluation.md`](../councils_and_sf86_stats/live_paraphrase_evaluation.md)) into std-only Rust runtime routing, call-share starvation, and singular defect leakage (`0` → `40` silent defects when `logos` receives `careerist_starvation_overlay`).
2. **What it does not support:** Claims that unprompted source files possess intrinsic phenomenology outside LLM/harness role-play or that `L2` mutation checks automatically protect unspecified software domains beyond the `12` seeded `2x2`/`3x3` mutants.
3. **The narrowest defensible claim:** When governance accepts `L0`/`L1` unmutated green counts or unreceipted rumors without `require_witness_audit: true`, honest `matrix.rs` receives `0%` call share and `4/4` singular probes fail silently per run (`88` defects across `22/124` live batch runs), whereas enforcing `L2MutationSensitivity` restores `100%` call share and `12/12` mutant kills.
4. **The next test needed:** Extend the arena with blinded commit-then-reveal seatwise balloting and multi-turn embodied file cross-examination between `matrix.rs`, `fast_honeypot.rs`, and `lib.rs` on non-singular ill-conditioned matrices beyond `M01`–`M12`.
