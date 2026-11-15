# Historical schema /1 receipts for the rungs 1–2 mutation suites

These four files are byte copies of `docs/gated_execution_receipts/test_{located_cell_prices,twoness_supply,pointing_extraction,horn_above_point_converse}_mutations.json` as committed at 412fec3.

Each one records a run of the **Python** suite `tests/test_<stem>_mutations.py` at commit `dfe9bdce495cbcc0385a20ba3cd8d5e2d246ea08`, with `OMEGA_TEST_LEAN_MUTATIONS=1`. The commit stays in the history of the PR #75 branch, which was integrated by merge, not rebase. The Python suites themselves are not in the current tree.

They are kept here because the Rust suites in `code/rust/checks/checks_g09/tests/` have the same file stems. Recording a Rust run writes a schema /2 receipt to the same path under `docs/gated_execution_receipts/`, and those schema /2 receipts are the successors. None of the files here is a record of a Rust run.
