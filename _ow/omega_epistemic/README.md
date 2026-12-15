# omega_epistemic — Renormalization over Epistemic Fibre Bundles

An experimental reasoning engine built from quantum mathematics (density
operators, channels, holonomy, interference), obstruction calculus (exact SAT
cores, F2 cohomological certificates, sheaf gluing, contextuality witnesses)
and renormalization (protected-query preservation, relevance witnesses,
fixed points of abstraction).

**AuthorityEffect: None.**

## Quickstart

```sh
cargo build                # zero dependencies; builds offline
cargo test                 # 95 tests: 87 unit + 8 integration
cargo run --release --example bench          # benchmark tables -> receipts/bench.md
cargo run -- --problem all --budget 8 --seed 42 --out receipts
```

The engine runs entirely offline through the replay provider; no model calls,
no network. Every experiment is reproducible from its recorded seed; every
receipt stream carries an FNV digest (determinism is tested).

## What was recovered and what is new

See `SOURCE_MAP.tsv` (artifact origins, including the historical estate
probes of `dbccpage/omega_codex`), `CLAIM_LEDGER.tsv` (every claim with
status and evidence), and `EPISTEMIC_REASONING.md` (the research report:
derivations, experiments, results, negative results, and the final table).

## Layout

```text
omega_epistemic/
  Cargo.toml            zero dependencies, edition 2021
  src/
    numeric.rs           complex arithmetic, tolerance policy
    linalg.rs            small dense linear algebra: Jacobi eigenvalues via
                         real embedding, partial trace, Denman-Beavers sqrt
    density.rs           validated density operators; evidence/prior split;
                         entropy/purity/fidelity/trace distance as Diagnostic
    channel.rs           Kraus channels; bitwise-exact vs numerical admission;
                         the historical floating-point refusal boundary
    authority.rs         Diagnostic / ExactVerdict / JSONL Ledger
    obstruction.rs       exact SAT + cores, affine F2 solver with dual
                         certificates, finite sheaf gluing, KCBS witness
    coarse.rs            renormalization: Heisenberg defect, uniform residual,
                         preservation decision, relevance witnesses, fixed points
    sign.rs              signed graphs: gauge invariance of cycle parity,
                         block-spin erasure, fenced gauge-orbit count
    bundle.rs            epistemic fibre bundles; holonomy classification
    argument.rs          mixture vs coherent lift; phases from declared transport
    prompt.rs            order divergence Delta_AB; set-model check; noise
    search.rs            retention / beam / spectral search with receipts
    question.rs          next-question policies; exact elimination semantics
    provider.rs          offline replay providers (the LLM boundary)
    engine.rs            end-to-end pipeline with budget and receipts
  tests/                 integration tests (offline, deterministic)
  examples/              one demonstration per mechanism + the bench runner
  lean/                  machine-checked compact results (Lean 4.15.0)
  fixtures/              problem specifications (triangle, triage, prompt-order)
  receipts/              JSONL ledgers, reports, and bench logs
  benchmarks/RESULTS.md  benchmark summary
```

## Authority discipline (recovered from the historical estate)

- Floating-point values are diagnostics; they never become verdicts
  (`authority::try_promote_diagnostic` is the explicit, always-refusing
  boundary; `Diagnostic` carries no ordering).
- Acceptance cites `ExactVerdict` only: brute-force SAT, F2 Gaussian
  elimination with verified certificates, exhaustive finite checks,
  bitwise-exact zero residuals on dyadic arithmetic.
- Cycle-sign verdicts record gauge invariance, block-spin erasure, and a
  fenced orbit count. A request past the fence is a refusal, and a missing
  edge is an error.
- Density constructors reject non-Hermitian, non-PSD, wrong-trace inputs.
- Zero evidence never silently becomes a uniform state; a uniform prior is
  an explicit `Prior::Uniform` admission.
- An f64 Kraus defect never admits a channel exactly
  (`Channel::refuse_float_admission` mirrors the historical boundary); exact
  admission requires bitwise-zero trace-preservation residual (dyadic
  constructions).
- Hypotheses are eliminated only on declared impossibility (probability
  exactly 0 — source-bound evidence); soft likelihoods are diagnostics.
- Never infer correctness from confidence, coherence, purity or low entropy.
- Every proposed, evaluated, rejected, pruned and accepted candidate is
  recorded in the ledger, with an accounting invariant checked by tests.

## Reproducing everything

```sh
cargo test --quiet                          # 95 tests
cargo run --release --example bench         # tables in receipts/bench.md
cargo run -- --problem all --out receipts   # engine receipts
( cd lean && lean OmegaEpistemic.lean )     # needs a Lean 4.15.0 toolchain
```

The Lean receipt in `receipts/lean_check.txt` records the verified run
(exit 0; only standard `propext`; no `sorry`, no custom axioms).
