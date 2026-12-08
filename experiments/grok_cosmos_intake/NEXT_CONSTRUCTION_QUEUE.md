# Next construction queue

The first assembly is a working route with residuals. The next construction is the open `OWE-05` external license. Do not treat this queue as already executed.

## Stop

`cosmos_assembly` stops on `Decision::Collision` for `(hist_x, hist_y)` under `Report::Forgotten`, and on `Layer8Fda` with `AuthorityToken = None`. `OWE-05` is open. `GEN-WDP-O01` through `GEN-WDP-O05` are open. `Terms`, `holds_on`, and `supplies_terms` stay canonical. “before admission and demand” is not a rename target.

## Next

1. Supply the `OWE-05` license on its stated terms, or leave it open. The assembly does not derive `(X, report, UniqueFibers)` from raw `<>`.
2. Wire a verified external grant for `Layer8Fda` and `PrimeDescentCoordinator`, or leave `EXTERNAL_GRANT_VERIFIER_UNAVAILABLE` in force. Do not close `GEN-WDP-O01` through `GEN-WDP-O05` by a flag.
3. `diag(1, -1)` check executed in PR #1128 review (`cargo test --offline --manifest-path code/rust/Cargo.toml -p engine_wdp --test reconstruction_certificate_guard`, `4 passed; 0 failed`): confirms the congruent Witt/hyperbolic plane `[[0, 1], [1, 0]]` (`det = -1`) is accepted while literal non-Toeplitz `diag(1, -1)` is rejected with `Rejection::NotIsometric` under companion shift `T e_0 = e_1`. Update `ANA-004-WDP/README.md:263-269` wording in its own paper slice.
4. Add ledger rows for `ANA-005` and `ANA-006` without rewriting the narrower `CLAIM_LEDGER.md` header by assembly.
5. Reconcile 4802 DAG nodes with 3401 spine assignments. The difference was recorded, not recomputed.
6. Extend the DDC agent contract past F2 only as a later construction. The assembly refused letter `C` in `allowed_operations`.
7. Reconcile `LGGR_ARCHIVE` with `LGGR_COSMOS_ARCHIVE` (all 8 `LGGR_PAPERS` folders now reside under `atlas/papers/000_anomalon_cosmos/ANA-005-LGGR` while `atlas/papers/005_local_green_global_red_lggr` is absent on disk, and `code/rust/lggr/repo.rs` also carries pre-existing `lean4/DerivationSources/Lggr` vs `fm/lean/ProofChecks/DerivationSources/Lggr` drift causing `repo::tests::map_round_trips` to fail), plus the volume-count mismatch I–VII / six / viii / I–VIII. `composition_case` ran; `repo.rs` path reconciliation remains queued.
8. Join `experiments/anomalon` swarm claim handling to `ANA-006` only where a source already states the join. The README companion and the `swarm_kernel` check are not that derivation.
9. Execute `SwarmClaimLedgerContract.lean` and `SelfUpdateAdoptionGate.lean` only as a registered Lake target. They were cited and not run. Do not invent a Lake package named `AnomalonCosmos`.
10. Leave S(n) versus MSS-N, cognitive operations, a live swarm rewrite, finite QM axiom selection, MUB(6), Majorana, continuum physics, AGI, and ASI on this queue. The MUB runner does not gain the Gemini, OpenRouter, or Fugu mix.

## Already on the runnable interface

Actor: `code/rust/wdp/ddc/agent_contract.rs`. Institution: `code/rust/wdp/institution.rs`. Swarm: `experiments/anomalon/swarm/README.md` and `ddc::swarm_kernel`. Finite QM: `code/rust/wdp/coda/q/finite_qm_types.rs`. MUB request and receipt machinery: `atlas/papers/006_quantum_mechanics_and_gravity/006_mub`, source reference only.
