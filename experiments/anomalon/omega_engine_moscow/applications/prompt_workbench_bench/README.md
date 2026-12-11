# Procurement comparison harness

This is a narrow synthetic experiment using real offline Rust preparation and
the existing accounted OpenRouter gateway. Read [the v6 protocol](protocol_v6.md)
and [the immutable v4 protocol](evidence/v4/implementation-used/PROTOCOL.md)
and [the historical status](experiment_status.md). The [v6 results](results_v6.md) compare a plain prompt, exact v5 Workbench and
revised formatting on fresh matched tasks. V4/v5 remain intact. Recovered historical scripts
and aggregates do not replace deleted provider replies or accounting receipts.

The Rust owner is `omega_engine/crates_rs/omega_prompt_workbench`, with the
`ab_workbench` binary introduced in migration PR #1520. `build_verified.py` records
the base commit, any local source patch, compiler versions, binary hash and 5,000+
tracked build-input hashes checked unchanged across compilation. `prepare.py`
checks those inputs again, snapshots source bytes as JSON data, and freezes both
prompt arms, the independent generator, scorer, protocol and provider adapter
hashes. Source snapshots contain no loose Rust files outside the canonical owner.
They are evidence capsules, not standalone distribution/build packages.

The new baseline explicitly receives the same U1–U5 registry, always-required U5,
status, cheapest-choice and response-shape rules as B. B adds host extraction,
declared unknowns, catalogue clauses and prompt structure. The scorer uses only
generator truth. It does not call the Workbench or grade explanation quality.

Keep run and mirror roots **outside the checkout**, in two distinct directories.
Before every batch, both roots receive intent records. Each settled receipt,
wire and post-batch ledger snapshot is mirrored. An intent without a receipt,
missing copy, changed binary/source, accounting failure or model mismatch stops
the run without an automatic retry. The interrupted v3 actions are quarantined;
none are retried as v5. A second directory protects against checkout cleanup,
not disk failure or an actor deliberately deleting both copies.

Commands from this directory, with complete paths substituted:

```powershell
$benchPython = 'C:\Users\a343o\source\repos\proposal_fidelity_protocol_pfp\.venv\Scripts\python.exe'
& $benchPython -m unittest -v test_bench
& $benchPython build_verified.py <repository> <outside-build-receipt.json>
& $benchPython prepare.py <outside-run> --mirror <outside-mirror> --binary <ab_workbench.exe> --repository <repository> --build-receipt <outside-build-receipt.json> --legacy-binary <retained-v5-ab_workbench.exe>
& $benchPython calibrate.py <outside-run> --binary <ab_workbench.exe>
& $benchPython run_arms.py <outside-run> --mirror <outside-mirror> --binary <ab_workbench.exe> --env-file <repository/.env> --legacy-binary <retained-v5-ab_workbench.exe>
& $benchPython score.py <outside-run>
& $benchPython audit_accounting.py <outside-run> --export <outside-run/accounting-states.jsonl>
& $benchPython -B evidence.py <outside-run> --pack-to <new-evidence-directory>
& $benchPython -B evidence.py <evidence-directory> --expected-manifest <published-manifest-sha256>
```

`run_arms.py` makes paid requests. Review the frozen manifest and current prices
first. The nine $0.05 allowances limit host admission; they are not provider hard
spend caps. Keys remain in the explicitly named local `.env` and are never sent
to the model or copied into evidence. The external PFP checkout/virtual environment
and cached Rust registry dependencies are prerequisites, not vendored software.

`evidence.py` verifies exact inventories, regular files and directories, source
and implementation hashes, request/reply/wire bindings, model identity, all 540
receipts, the independent primary score and exported accounting states. It
re-enumerates and re-hashes after analysis. Same-byte NTFS junctions, changed
payloads, unreadable traversal and nonregular controls are covered by tests.
Ledger rounding is checked per call. These checks do not provide provider
signatures, independent billing verification or protection against every local
filesystem race. Python assertion-disabled verification is refused.

No model quality, EIS learning, antibody efficacy, formal operad correctness or
general semantic improvement follows from satisfying these finite field checks.
Any result must retain the independent phrasing/extraction slice and historical
design changes. Do not erase failed, confounded or interrupted runs.

For a standalone evidence copy, invoke its archived verifier with `python -B`.
Bytecode generation inside an immutable capsule creates unlisted members and
is correctly refused; do not weaken the inventory check to allow that cache.

The local conftest.py executes the maintained suite and every archived suite
in fresh processes and temporary implementation copies for repository
importlib-mode pytest. This prevents cross-version imports and keeps
fixtures outside sealed capsules. Verify both capsules after the test run.

V6 collection requires the retained exact v5 binary as a matched control.
Portable replay does not require either executable. build_verified.py accepts
an optional --target-dir to reuse a cache when validating a managed worktree.
