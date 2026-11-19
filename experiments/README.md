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
| `swarm3/` | Five-seat OpenAI swarm with optional local Rust/Lean execution, advisory falsifiers and an integrator. Generated code is recorded without execution by default; results retain candidate status. | No DAG promotion. `review_293.md` records the finite p=5 classification and follow-up repairs; `review_293_replay.json` binds the native Lean, Rust and PowerShell checks to their source bytes. One general `contract.md` plus one file per family in `families/`; problems in `problems/` name their family (`calibration_seed_false.md`, the explicitly scoped p=7 `phase_kernels_place_cost.md`). |
| `institutional_dark_age/` | Two-round Astra 6.2 (`effort=max`) investigation, adversarial review (`AST-08`), bounded repair (`REPAIR-01`), Lean 4.33.0 core formalizations, and claim adjudication on `institutional_dark_age_review_bundle`. | Relocated candidate Rust verifier (`code/cognitive_warfare/src/institutional_dark_age.rs`), `8`-test integration suite (`code/cognitive_warfare/tests/institutional_dark_age.rs`), flattened `code/cognitive_warfare/src/` Papers 009–011 modules, and core Lean checks under `experiments/institutional_dark_age/lean4/` (`15 + 9` theorems in `{propext, Quot.sound}`). No DAG node promotion yet. |

Started 2026-11-17 at Jeremy's request.
