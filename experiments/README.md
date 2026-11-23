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
| [Grade 5 campaign](grade5_campaign/README.md) | Resumable proof search across five open obligations. | [Proofs, countermodels and provider receipts](../dag/derivations/integration/grade5_directed_search/campaign_evidence/README.md) |
| [Finite to continuum](finite_to_continuum/README.md) | Authoring home of the [monograph](finite_to_continuum/paper.md) on finite readings, their limits, and the states that realize them. | The [finite-to-continuum DAG entry](../dag/derivations/08_finite_to_continuum/ftc_finite_to_continuum.md) and the manuscript's claim ledger identify the results and their terms. |
| [Swarm3 archive](https://github.com/dbccpage/anomalon/tree/8c0a3919912078101362db744d557bd15b263691/omega_engine_ppo/architecture_review/swarm3) | Five-seat experiment with a frozen claim, advisory critique, and a local evidence step. | The source files moved to Anomalon alongside the Witnessed Reasoning Swarm design. The archived review records the finite p=5 findings and their replay. |
| [Institutional knowledge transfer](institutional_knowledge_transfer/README.md) | Tracks what a receiver can decode, justify, apply and teach after disconnection. | [Research report](institutional_knowledge_transfer/research_report.md) and [joint paper collection](../atlas/archive/100_cognitive_warfare/README.md). |
| [Institutional Darkening](institutional_dark_age/README.md) | Two-round Astra 6.2 (`effort=max`) investigation, adversarial review (`AST-08`), bounded repair (`REPAIR-01`), Lean 4.33.0 core formalizations, and claim adjudication on `institutional_dark_age_review_bundle`. | Relocated candidate Rust verifier (`code/rust/src/cognitive_warfare/src/institutional_dark_age.rs`), `8`-test integration suite (`code/rust/src/cognitive_warfare/tests/institutional_dark_age.rs`), flattened `code/rust/src/cognitive_warfare/src/` Papers 009–011 modules, and core Lean checks under `experiments/institutional_dark_age/lean4/` (`15 + 9` theorems in `{propext, Quot.sound}`). No DAG node promotion yet. |
| [Chalmers](chalmers/README.md) | Consolidated working manuscript, finite quantum-clock, action-phase projection, and enacted-process verifiers, plus relocated encounter, qualia-probe, and path-integral sources (`chalmers/sources/`). | Encounter clock and testimony controls landed in `DER-16570` and `DER-16571` ([Encounter and replay](../dag/derivations/integration/encounter_and_replay/README.md)); the consolidated Chalmers manuscript, action-phase obstruction results, and enacted-process calculations have not landed as DAG nodes. |
| [Witnessed-Difference Erasure](computation/witnessed_difference_erasure/README.md) | Working paper (`v0.4`), exact integer replays, and 13 core-only Lean 4.33.0 slices around `OWE-51`: `0`-axiom second-end erasure equivalence + fixed-output-length-charge separation + shared-first-end two-target symmetry (`DER-44985`), 1-bit witness erasure and monotone 3-occurrence machine reduction (`DER-44977`), boundary patch classification (`DER-44978`), Fano-free `AG(2,3)` obstructions and parsimonious `×1` double-punctured `AG(2,3)` patch (`DER-44979`), involution counting barriers (`DER-44980`), bounded-query oracle cost-model independence (`DER-44981`), arbitrary-arity strictly linear `×1` parsimonious realization (`DER-44982`), Fano dual-interface retraction + matchgate crossing cancellation (`4 -> 1`, `2^k -> 2`) + exponential easy-chain binary-affine-cover lower bound (`DER-44983`), `SupportDeriv` vs. `CountDeriv` separation + all-length chain gluing (`≤ 2`) + Petersen reversal barrier (`≥ 5`, `DER-44984`), direct strictly 3-uniform linear compiler on `LocalTableau.Machine` (`DER-44986`), unbounded-loop oracle-tape Baker–Gill–Solovay separation on `StandardTapeClasses` (`DER-44987`), `CountDeriv` treewidth and exact-`Int` factor-rank lower bounds vs. constant-arity chains (`DER-44988`), and an explicit infinite constant-degree zig-zag expander family (`N_t = 37^{6+8t}`, `λ ≤ 3/5`, reversal `≥ 370,000 * N_t`, read-once contraction `≥ 2^(N_t/43)`, `DER-44989`); plus `29_computation` / `authorization_an_incompleteness_theory` reconciliation. | Formal slices landed in `DER-44977`–`DER-44989` ([`29_computation`](../dag/derivations/29_computation/README.md)), `lean4/Computation/`, and verified Lean receipts (`330` public theorems, `68` zero-axiom, in `[propext, Quot.sound]`); `tfqm_auth_incompleteness` repaired (`32/32` offline tests + explicit Lean 4.35.0 `formal_replay: pass`, audited for `OWE-4264`); `OWE-51` stays `OPEN`. |

## Swarm3 relocation

The archive contains the same 55 Git blobs as the pinned Omega Codex source. Older evidence can still resolve its original source paths at that revision. [Original Swarm3 tree](https://github.com/dbccpage/omega_codex/tree/13b2038047214bbb70fc225136fd3caa6ead497a/experiments/swarm3)

The `OWE-206` document reference leads here. The frozen problem was written for `OWE-201` and is preserved at both revisions. [Original problem](https://github.com/dbccpage/omega_codex/blob/13b2038047214bbb70fc225136fd3caa6ead497a/experiments/swarm3/problems/left_tail_06_owe201_formers.md) · [Relocated problem](https://github.com/dbccpage/anomalon/blob/8c0a3919912078101362db744d557bd15b263691/omega_engine_ppo/architecture_review/swarm3/problems/left_tail_06_owe201_formers.md)

The DER-14852 regression loads the frozen family and held-out manifest from the Omega Codex Git objects and checks their existing SHA-256 commitments. [Frozen learning swarm family](https://github.com/dbccpage/omega_codex/blob/13b2038047214bbb70fc225136fd3caa6ead497a/experiments/swarm3/families/learning_swarm.md) · [Frozen 32-obligation manifest](https://github.com/dbccpage/omega_codex/blob/13b2038047214bbb70fc225136fd3caa6ead497a/experiments/swarm3/problems/learning_swarm_03_heldout_32_manifest.md)

The archived phase-kernel problem and its review retain the source for the quantum intake. [Phase-kernel problem](https://github.com/dbccpage/anomalon/blob/8c0a3919912078101362db744d557bd15b263691/omega_engine_ppo/architecture_review/swarm3/problems/phase_kernels_place_cost.md) · [Finite replay review](https://github.com/dbccpage/anomalon/blob/8c0a3919912078101362db744d557bd15b263691/omega_engine_ppo/architecture_review/swarm3/review_293.md)

## Chalmers consolidation

`experiments/chalmers/` consolidates the v1 Chalmers drafts (`sources/chalmers_v1/`), the 49 Git blobs of `experiments/gerunds_reunion_astra` (`sources/gerunds_reunion_astra/`), and the 8 Git blobs of `experiments/qualia_qm_gr_probe` (`sources/qualia_qm_gr_probe/`) with unchanged bytes from commit `c609ca44f29446275d8de494fe06940773584c3d`, together with the 7 Git blobs of `experiments/qm_path_integral_projection` (`sources/qm_path_integral_projection/`) with unchanged bytes from commit `cb6c5f298154d7af588a67f7db94a15546ff66a8`. Older evidence and historical scripts can still resolve the pre-consolidation paths at those revisions. [Original `gerunds_reunion_astra` tree](https://github.com/dbccpage/omega_codex/tree/c609ca44f29446275d8de494fe06940773584c3d/experiments/gerunds_reunion_astra) · [Original `qualia_qm_gr_probe` tree](https://github.com/dbccpage/omega_codex/tree/c609ca44f29446275d8de494fe06940773584c3d/experiments/qualia_qm_gr_probe) · [Original `qm_path_integral_projection` tree](https://github.com/dbccpage/omega_codex/tree/cb6c5f298154d7af588a67f7db94a15546ff66a8/experiments/qm_path_integral_projection)

The archived Encounter and Living Decision PowerShell gates locate the repository root by counting parent directories. To reproduce those gates against their original layout, run these commands from the repository root with a fresh worktree path. The unified package gate uses the relocated Python suites directly.

```sh
git worktree add --detach ../omega-reunion-replay c609ca44f29446275d8de494fe06940773584c3d
pwsh -NoProfile -File ../omega-reunion-replay/experiments/gerunds_reunion_astra/scripts/verify_living_decision.ps1
pwsh -NoProfile -File ../omega-reunion-replay/experiments/gerunds_reunion_astra/scripts/run_lean_gate_t01_t03_t06.ps1
```

The `DER-16570` and `DER-16571` document references and the [encounter replay guide](../dag/derivations/integration/encounter_and_replay/README.md) now point to [Relocated protocol and physical terms](chalmers/sources/gerunds_reunion_astra/docs/tally_and_experience.md) and [Relocated finite fixtures](chalmers/sources/gerunds_reunion_astra/code/python/test_encounter_targets.py). [Original protocol and physical terms](https://github.com/dbccpage/omega_codex/blob/c609ca44f29446275d8de494fe06940773584c3d/experiments/gerunds_reunion_astra/docs/tally_and_experience.md)

Started 2026-11-17 at Jeremy's request.
