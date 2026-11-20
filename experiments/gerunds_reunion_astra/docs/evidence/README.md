# Evidence for the reunion paper

The [encounter register](../encounter_register.md) gives the ten targets and the case M verdict. Paths in the [evidence index](next_ten_evidence_index.json) are relative to the experiment unless the entry supplies its own revision or repository.

| Record | What it contains |
| --- | --- |
| [Encounter replay](encounter_module_replay.json) | The verified and verbatim T01, T03 and T06 inputs, the expected historical T03 failure, and the case M schedule and payoff checks. |
| [Living Decision and lamp replay](lamp_module_replay.json) | Both compiled T06 tables, the 36 named Lean declarations in this gate, and 25 named Rust tests. |
| [Decision-review replay](decision_review_replay.json) | Five exact Python controls and the two revised Rust suites, with source and dependency hashes. |
| [Prior lamp replay](lamp_replay.json) | The earlier run on the module paths and digests recorded at the time. |
| [Astra run archive](astra_runs.zip) | All 21 paired prompts, public replies, reviewed summaries, and the original manifests and receipts. The [run guide](../derivations.md#astra-run-records) identifies individual members. |

The receipts preserve the paths used when the commands ran. The [scripts guide](../../scripts/README.md) lists the current gate commands. The old gate paths and the two earlier Rust suite inputs are recoverable at the [baseline revision](https://github.com/dbccpage/omega_codex/tree/89d49482917f2dd71230c7fa04dc7e04040895ed/experiments/gerunds_reunion_astra). The [paper checker](../../tools/check_paper.py) verifies the current files, maps the renamed verbatim controls to their recorded digests, and can also check the original Git bytes with `--verify-history`. For a historical file in the index, use the path at its recorded revision.
