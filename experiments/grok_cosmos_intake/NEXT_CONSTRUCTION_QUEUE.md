# Next construction queue

The first assembly is a working route with residuals. The next construction is the open `OWE-05` external license. Do not treat this queue as already executed.

## Stop

`cosmos_assembly` stops on `Decision::Collision` for `(hist_x, hist_y)` under `Report::Forgotten`, and on `Layer8Fda` with `AuthorityToken = None`. `OWE-05` is open. `GEN-WDP-O01` through `GEN-WDP-O05` are open. `Terms`, `holds_on`, and `supplies_terms` stay canonical. “before admission and demand” is not a rename target.

## Next

1. Supply the `OWE-05` license on its stated terms, or leave it open. The assembly does not derive `(X, report, UniqueFibers)` from raw `<>`.
2. Wire a verified external grant for `Layer8Fda` and `PrimeDescentCoordinator`, or leave `EXTERNAL_GRANT_VERIFIER_UNAVAILABLE` in force. Do not close `GEN-WDP-O01` through `GEN-WDP-O05` by a flag.
3. **Completed in reconciliation slice:** `diag(1, -1)` guard check (`reconstruction_certificate_guard`, `4 passed`) and `ANA-004-WDP/README.md` wording update landed (Witt `[[0, 1], [1, 0]]` accepted; literal non-Toeplitz `diag(1, -1)` rejected with `NotIsometric`).
4. **Completed in reconciliation slice:** Added extended `ANA-005` / `ANA-006` / `AC-06-03` rows in `atlas/papers/000_anomalon_cosmos/CLAIM_LEDGER.md` §4 without altering the narrower `<>` → `ANA-004-WDP` §1 table.
5. **Completed in reconciliation slice:** Reconciled `4,802` DAG nodes (`derivation_dag.json`, `taxonomy/summary.json`), `3,401` explicit `codex_spine.json` assignments (`1,401` unsorted: `1,303 DERIVED`, `98 OWED`), and `4,790` (`3,401 + 1,389`) in historical `codex_spine.md` (`12` later added nodes) in `CLAIM_LEDGER.md` §5.
6. Extend the DDC agent contract past F2 only as a later construction. The assembly refused letter `C` in `allowed_operations`.
7. **Rust `repo.rs` completed; volume-prose split open:** Reconciled `LGGR_ARCHIVE` and `LGGR_COSMOS_ARCHIVE` to `atlas/papers/000_anomalon_cosmos/ANA-005-LGGR` and fixed `fm/lean/ProofChecks/DerivationSources/Lggr/` mapping in `code/rust/lggr/repo.rs` (`cargo test --offline -p lggr_derivations --lib`: `2 passed; 0 failed`). Volume-count prose mismatch I–VII / six / viii / I–VIII remains separate in `ANA-005-LGGR`.
8. Join `experiments/anomalon` swarm claim handling to `ANA-006` only where a source already states the join. The README companion and the `swarm_kernel` check are not that derivation.
9. **Completed in reconciliation slice:** Registered and built `WitnessedDifference.SwarmClaimLedgerContract` and `WitnessedDifference.SelfUpdateAdoptionGate` under `fm/lean/lakefile.toml` (package `Eschaton`, `v4.33.0`, `23` jobs PASS) and mirrored in root `lakefile.toml`, with `#print axioms` census (`48` public theorems, `{propext, Quot.sound}` only, `0` `Classical.choice`, `0` `sorry`).
10. Leave S(n) versus MSS-N, cognitive operations, a live swarm rewrite, finite QM axiom selection, MUB(6), Majorana, continuum physics, AGI, and ASI on this queue. The MUB runner does not gain the Gemini, OpenRouter, or Fugu mix.

## Already on the runnable interface

Actor: `code/rust/wdp/ddc/agent_contract.rs`. Institution: `code/rust/wdp/institution.rs`. Swarm: `experiments/anomalon/swarm/README.md` and `ddc::swarm_kernel`. Finite QM: `code/rust/wdp/coda/q/finite_qm_types.rs`. MUB request and receipt machinery: `atlas/papers/006_quantum_mechanics_and_gravity/006_mub`, source reference only.
