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
| `swarm3/` | Five-seat OpenAI swarm (Sol and Astra proposers, local rustc/lean check, Sol falsifiers, Astra integrator) for the phase-kernel problem family. Laptop only: the cloud box cannot reach OpenAI. | Nothing yet. First problems: `problem_seed_false.md` (calibration), `problem_place_cost.md`. |

Started 2026-11-17 at Jeremy's request.
