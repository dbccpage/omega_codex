# experiments/

Runnable experiments that are not results yet: swarm tools, their problem files, and
probes we may throw away. Nothing here counts as a result. A finding from an experiment
lands only when it reaches the DAG (`dag/derivation_dag.json`, `dag/derivations/`),
`lean4/` or `code/rust/`, with its receipt.

Rules for this folder:

- One subfolder per experiment, with a README that says what it asks, how to run it,
  and where its findings went (or "nothing landed").
- No API keys. Scripts read `omega_codex/.env` at run time and never print it.
- Run output and response caches (`runs/`, `cache/`) are git-ignored; keep only what a
  reviewer needs to rerun the experiment.
- Same words rule as the rest of the repo: say "terms", no floats in solver code.

| Folder | What it is | Landed |
|---|---|---|
| `swarm3/` | Five-seat OpenAI swarm with optional local Rust/Lean execution, advisory falsifiers and an integrator. Generated code is recorded without execution by default; results retain candidate status. | No DAG promotion. `review_293.md` records the finite p=5 classification, regression sources and pending native gates. Problems: `problem_seed_false.md` and the explicitly scoped p=7 `problem_place_cost.md`. |

Started 2026-11-17 at Jeremy's request.
