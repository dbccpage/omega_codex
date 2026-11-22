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
| [Finite to continuum](finite_to_continuum/README.md) | Authoring home of the [monograph](finite_to_continuum/paper.md) on finite readings, their limits, and the states that realize them. | The [finite-to-continuum DAG entry](../dag/derivations/08_finite_to_continuum/ftc_finite_to_continuum.md) and the manuscript's claim ledger identify the results and their terms. |
| [Swarm3 archive](https://github.com/dbccpage/anomalon/tree/8c0a3919912078101362db744d557bd15b263691/omega_engine_ppo/architecture_review/swarm3) | Five-seat experiment with a frozen claim, advisory critique, and a local evidence step. | The source files moved to Anomalon alongside the Witnessed Reasoning Swarm design. The archived review records the finite p=5 findings and their replay. |
| [Institutional knowledge transfer](institutional_knowledge_transfer/README.md) | Tracks what a receiver can decode, justify, apply and teach after disconnection. | [Research report](institutional_knowledge_transfer/research_report.md) and [joint paper collection](../atlas/archive/100_cognitive_warfare/README.md). |
| [Institutional Darkening](institutional_dark_age/README.md) | Two-round Astra 6.2 (`effort=max`) investigation, adversarial review (`AST-08`), bounded repair (`REPAIR-01`), Lean 4.33.0 core formalizations, and claim adjudication on `institutional_dark_age_review_bundle`. | Relocated candidate Rust verifier (`code/rust/src/cognitive_warfare/src/institutional_dark_age.rs`), `8`-test integration suite (`code/rust/src/cognitive_warfare/tests/institutional_dark_age.rs`), flattened `code/rust/src/cognitive_warfare/src/` Papers 009–011 modules, and core Lean checks under `experiments/institutional_dark_age/lean4/` (`15 + 9` theorems in `{propext, Quot.sound}`). No DAG node promotion yet. |

## Swarm3 relocation

The archive contains the same 55 Git blobs as the pinned Omega Codex source. Older evidence can still resolve its original source paths at that revision. [Original Swarm3 tree](https://github.com/dbccpage/omega_codex/tree/13b2038047214bbb70fc225136fd3caa6ead497a/experiments/swarm3)

The `OWE-206` document reference leads here. The frozen problem was written for `OWE-201` and is preserved at both revisions. [Original problem](https://github.com/dbccpage/omega_codex/blob/13b2038047214bbb70fc225136fd3caa6ead497a/experiments/swarm3/problems/left_tail_06_owe201_formers.md) · [Relocated problem](https://github.com/dbccpage/anomalon/blob/8c0a3919912078101362db744d557bd15b263691/omega_engine_ppo/architecture_review/swarm3/problems/left_tail_06_owe201_formers.md)

The DER-14852 regression loads the frozen family and held-out manifest from the Omega Codex Git objects and checks their existing SHA-256 commitments. [Frozen learning swarm family](https://github.com/dbccpage/omega_codex/blob/13b2038047214bbb70fc225136fd3caa6ead497a/experiments/swarm3/families/learning_swarm.md) · [Frozen 32-obligation manifest](https://github.com/dbccpage/omega_codex/blob/13b2038047214bbb70fc225136fd3caa6ead497a/experiments/swarm3/problems/learning_swarm_03_heldout_32_manifest.md)

The archived phase-kernel problem and its review retain the source for the quantum intake. [Phase-kernel problem](https://github.com/dbccpage/anomalon/blob/8c0a3919912078101362db744d557bd15b263691/omega_engine_ppo/architecture_review/swarm3/problems/phase_kernels_place_cost.md) · [Finite replay review](https://github.com/dbccpage/anomalon/blob/8c0a3919912078101362db744d557bd15b263691/omega_engine_ppo/architecture_review/swarm3/review_293.md)

Started 2026-11-17 at Jeremy's request.
