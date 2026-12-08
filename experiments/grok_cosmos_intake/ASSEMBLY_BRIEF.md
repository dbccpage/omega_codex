# Assembly brief

Revision `8719c7fdefbd94d23939c9a26d1910395d2e36c8`. This is a working route with residuals. The next construction is the open `OWE-05` external license. The route does not implement that gap.

## What now works

`cargo run --manifest-path code/rust/Cargo.toml -p engine_wdp --bin cosmos_assembly` is the entry point. `autobins` is false. The bin is the explicit `[[bin]]` named `cosmos_assembly`. Two runs from that executable exited 0. Their stdout SHA-256 is `E4F7DA489A3B2F50CB04703A05B209EB7568EDAD41BB6A2B9A63747C217CBFAC` for both.

The run calls the existing owners and stops on `Decision::Collision` for `(hist_x, hist_y)` under report `forgotten`, including after the continuation id is changed from `now` to `regen-wrapper`. `OWE-05` is printed `OPEN`. It is not closed. `GEN-WDP-O01` through `GEN-WDP-O05` stay open.

Captured lines:

- Foundation: `edges_x=[0, 0, 0]` anchor `0`, `edges_y=[0, 0, 0]` anchor `1`, `check_x=Ok(true)`, `check_y=Ok(false)`.
- Report and question: collision answers `[Boolean(true), Boolean(false)]` and `[Boolean(true), Boolean(true)]` on the forgotten report.
- Obstruction: `SheafGluingObstruction` at `x0` with values `0` and `1`. `is_compatible=false`.
- Repair: `repair_steps=1` from `genesis_report_runtime::evaluate`. The anchor values `0` and `1` are the `C^0` separation the encoder returned.
- DDC record: tape letter `T`, `initial_phi1=1/10`, `authority_effect=None`. An F2 work packet is accepted. `allowed_operations` containing `C` is refused because it is not a subset of `E/R/I/M/T`.
- CODA: anchored pipeline `terminal=ClosedResidual`, `firewall=RouteClosedResidual`, token none.
- Layer 8: zero defect is `RouteClosedResidual` with token none. A supplied grant is `RouteRefused` with `EXTERNAL_GRANT_VERIFIER_UNAVAILABLE` and token none.
- Prime: `DIAGNOSTIC_ONLY`, `laws_passed=false`, `authority_effect=None`, final `phi1=0`, `gamma2=0`. A supplied grant is refused with `EXTERNAL_GRANT_VERIFIER_UNAVAILABLE`.
- LGGR: `composition_case` returned `singles=[true, true]`, `global=false`, `evaluator_defect=-1`. That call is an implementation join, not a mathematical derivation.
- Actor and swarm: F2 packet accepted at ceiling `AuthorityEffect::None`. Swarm letter `E` has authority `None`. Letter `Z` is refused.
- Institution: `sig_eq(0,0)=true`, `sig_eq(0,1)=false`.
- Finite QM: `FiniteQmContractV1` smoke hash matches the pin. This is not a MUB(6) classification.

The runnable interface also names, as source references, `experiments/anomalon/swarm/README.md`, `atlas/papers/006_quantum_mechanics_and_gravity/006_mub`, `SwarmClaimLedgerContract.lean`, and `SelfUpdateAdoptionGate.lean`. Lake was not run. The MUB runner was not edited.

## What was checked

The narrow target is the registered bin above. `cargo build -p engine_wdp --bin cosmos_assembly` exited 0, then the executable was run twice. No workspace-wide Cargo or Lake build is claimed as freshness. `diag(1, -1)` was not executed. The recorded contradiction stays visible. DAG node count 4802 and spine assignment count 3401 were not recomputed.

Canonical vocabulary remains `Terms`, `holds_on`, and `supplies_terms`. The phrase “before admission and demand” was not renamed.

## What changed

- `code/rust/wdp/bin/cosmos_assembly.rs` is the new entry point.
- `code/rust/wdp/Cargo.toml` registers that bin and depends on `lggr_derivations`.
- `code/rust/lggr/lib.rs` registers the existing `recovery` module so `selectors` can see `crate::recovery`.
- `code/rust/lggr/repo.rs` keeps `LGGR_ARCHIVE` as `atlas/papers/005_local_green_global_red_lggr` and names the cosmos path `LGGR_COSMOS_ARCHIVE`. The duplicate const did not compile. The two paths are not reconciled.
- `experiments/grok_cosmos_intake/STAR_MAP.md` and `STAR_MAP.json` record the route. Link labels are mathematical derivation, implementation, source reference, and open bridge.
- `experiments/grok_cosmos_intake/NEXT_CONSTRUCTION_QUEUE.md` is the next queue.
- Non-secret build receipts are under `experiments/grok_cosmos_intake/receipts/build/`.

The fifteen pre-session dirty paths were not restored. Their SHA-256 digests still match the verification list, and `006_mub/lean4/lakefile.toml` still contains `OneRayQuadBridge`.

## Next obstruction

`OWE-05` stays open: WDP does not derive the declared carriers from raw `<>`. The same run stops the authority firewall on a missing external verifier. Those two residuals are the next construction. See `NEXT_CONSTRUCTION_QUEUE.md`.

Provider calls are bound to this stdout. A model paragraph is not a substitute for the checks above. Gemini `gemini-3.5-flash-lite` returned HTTP 200 (`maxOutputTokens` 32768, temperature 0, id `t9kXa6L4CNru5NoPs6LQ4Qc`). OpenRouter free model `nvidia/nemotron-3-ultra-550b-a55b:free` returned HTTP 200 (`max_tokens` 32768, temperature 0, free routing, usage cost 0, id `gen-1796725203-A36sEE5y0edeDba2ukaM`). Fugu Max `fugu-max` returned HTTP 200 (`max_output_tokens` 32768, `store` false, id `resp-2fd0f8f13f5f`). Fugu Ultra `fugu-ultra-v2.0` is incomplete. Four requests timed out on read: `max_output_tokens` 32768 with a 180s client timeout, a second request at 32768, 16384 with a 180s client timeout, and 4096 with a 120s client timeout. The stored Ultra receipt is that last call: HTTP status 0, empty response id, outcome `The read operation timed out`. No Ultra response was invented. `OWE-05` stays open.
