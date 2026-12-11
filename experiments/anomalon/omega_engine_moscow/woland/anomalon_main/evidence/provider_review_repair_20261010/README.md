# Local validation evidence

Read `receipt.json` for exact source hashes, commands, versions, counts and limits.
`python-contracts.log` and `python-contracts.xml` record the complete focused replay.
`native-tests.log` records the native provider suite; its single ignored test is a
subprocess helper exercised by its parent test. `coverage.txt` and `coverage.json`
measure all production provider modules, excluding tests and evidence utilities.
`mutations.json` and the seven `mutation-*.log` files record real failing mutants.

Run the focused suite listed in the receipt after building the local host with:

```text
cargo build --manifest-path omega_engine/crates_rs/Cargo.toml --locked -p omega_symbol_game
cargo test --manifest-path omega_engine/crates_rs/Cargo.toml --locked -p omega_providers
```

Use Python 3.12 with the dependencies listed in the PR workflow. Select the host
built in this checkout with `OMEGA_SYMBOL_GAME_HOST`; put pytest's `--basetemp`
outside the repository. Coverage is optional for a functional replay. Local build
environment overrides are recorded because unrestricted parallel builds exceeded
this machine's available memory/disk space.

Run mutations separately, from the repository root:

```text
python omega_engine_providers/evidence/provider_review_repair_20261010/run_mutations.py
```

The runner temporarily changes one source file per probe, restores its exact
original bytes in `finally`, and writes ignored `.provider-mutation-*` outputs.
Do not run it concurrently with another test run or source edit. A collection
error does not count as a killed mutation.

`architecture-tests.log` and `architecture.log` retain the broader inherited
education-strands failure. The provider-specific scan is in
`architecture-provider.log`; the unchanged failing source hash is in the receipt.
Windows is the only locally executed platform. No live vendor calls, hosted CI,
Linux replay or complete-monorepo certification is represented by these files.
