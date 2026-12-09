# Anomalon Cosmos — First Working Assembly Route (`engine_wdp --bin cosmos_assembly`)

**AuthorityEffect:** None.  
**Parent Index:** [`README.md`](README.md) · [`CLAIM_LEDGER.md`](CLAIM_LEDGER.md) · [`ESTATE_INVENTORY.md`](ESTATE_INVENTORY.md)  
**Executable Entry Point:** [`code/rust/wdp/bin/cosmos_assembly.rs`](../../../code/rust/wdp/bin/cosmos_assembly.rs) (registered `[[bin]]` in [`code/rust/wdp/Cargo.toml`](../../../code/rust/wdp/Cargo.toml))  
**Intake & Star Map Companions:** [`COSMOS_CONSTRUCTION_PLAN.md`](../../../fm/lean/AnomalonCosmos/TheTowerOfBabel/COSMOS_CONSTRUCTION_PLAN.md) · [`CosmosAssemblyGate.lean`](../../../fm/lean/AnomalonCosmos/TheLibraryOfBabel/CosmosAssemblyGate.lean) · [`fm_lean_cosmos_inventory.yaml`](../../../fm/lean/AnomalonCosmos/TheTowerOfBabel/fm_lean_cosmos_inventory.yaml)

---

## 1. What This Assembly Route Executes

The registered binary `cosmos_assembly` connects existing canonical owners across `engine_wdp` and `lggr_derivations` in a single deterministic, fail-closed executable route (`AuthorityEffect: None`):

```powershell
cargo run --offline --manifest-path code/rust/Cargo.toml -p engine_wdp --bin cosmos_assembly
```

Every call in the driver is labeled accurately using four distinct Star Map link labels (`mathematical derivation`, `implementation`, `source reference`, `open bridge`). Calling two modules from one driver is an **implementation join**, not a mathematical derivation between their domains.

| Stage / Join | Canonical Owner Executed | Observed Output (Verified Live) | Link Label |
|---|---|---|---|
| **Foundation pair** | `engine_wdp::question_preserving_encoding::{encode_cochain, check}` | `edges_x = [0, 0, 0]` (`anchor_x = 0`, `Ok(true)`), `edges_y = [0, 0, 0]` (`anchor_y = 1`, `Ok(false)`) | `implementation` |
| **Report collision & replay** | `engine_wdp::genesis_report_runtime::evaluate` | `Decision::Collision` on `(hist_x, hist_y)` under `forgotten` (`now` and `regen-wrapper`), `repair_steps = 1` | `implementation` |
| **3-window gluing obstruction** | `engine_wdp::presheaf::solve_observer_descent` | `is_compatible = false`, `global_section = false`, `SheafGluingObstruction` at `x0` (`0` vs `1`) | `implementation` |
| **Authority firewall (Layer 8)** | `engine_wdp::coda::layer8_fda::Layer8Fda` | Zero defect with no grant: `RouteClosedResidual` (`token = None`); supplied grant: `RouteRefused` (`EXTERNAL_GRANT_VERIFIER_UNAVAILABLE`, `token = None`) | `implementation` |
| **CODA / DDC / Prime** | `evaluate_coda_pipeline_with_grant`, `DdcTapeParser`, `PrimeDescentCoordinator` | `ClosedResidual` / `RouteClosedResidual`; DDC letter `T`, `initial_phi1 = 1/10`, `authority_effect = None`; Prime `DIAGNOSTIC_ONLY`, `laws_passed = false`, grant refused (`EXTERNAL_GRANT_VERIFIER_UNAVAILABLE`) | `implementation` |
| **LGGR composition case** | `lggr_derivations::finite_cases::composition_case` | `singles = [true, true]`, `global = false`, `evaluator_defect = -1` (C05 counterexample, not a merge gate) | `implementation` |
| **Actor / Swarm / Institution** | `ddc::agent_contract`, `ddc::swarm_kernel`, `institution::Institution` | F2 packet accepted (`AuthorityEffect::None`), non-subset `C` refused; swarm letter `E` accepted (`None`), `Z` refused; `sig_eq(0,0) = true`, `sig_eq(0,1) = false` | `implementation` |
| **Finite QM smoke fixture** | `engine_wdp::coda::q::finite_qm_types::FiniteQmContractV1` | `FiniteQMContractV1` canonical SHA-256 matches `SMOKE_FIXTURE_SHA256` (no `MUB(6)` classification minted) | `implementation` |
| **Nilpotence relation** | `d1 * d0 = 0` (`CosmosSpineChecks.d1_comp_d0_eq_zero`) | Stated finite algebraic relation (driver does not add a new proof) | `mathematical derivation` |
| **Downstream references** | `006_mub`, `experiments/anomalon/swarm/README.md` | Named on interface; MUB runner unmodified | `source reference` |
| **Swarm & self-update Lean contracts** | `WitnessedDifference.SwarmClaimLedgerContract` (`DER-14852`) & `SelfUpdateAdoptionGate` (`DER-14900`) | Built via `lake -d fm/lean build` (`23` jobs PASS, `v4.33.0`, `Init`-only); `#print axioms`: `48` public theorems (`15` axiom-free, `4` `[propext]`, `29` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorry`) | `mathematical derivation` |
| **Cosmos assembly gate & DDC/Layer8 model** | [`TheLibraryOfBabel.CosmosAssemblyGate`](../../../fm/lean/AnomalonCosmos/TheLibraryOfBabel/CosmosAssemblyGate.lean) (bridged in [`aleph_001.lean`](../../../fm/lean/AnomalonCosmos/TheLibraryOfBabel/aleph_001.lean)) | Built `Init`-only (`v4.33.0`, `-DwarningAsError=true`, `0` `Classical.choice`, `0` `sorry`): 4-layer / `OWE-05` one-way barrier, 6-scale Star Map discipline, DDC `F2` `{E,R,I,M,T}` gate, `Layer8Fda` & Prime no-minting theorems, `VOCAB-FOUR`, demand separation, and twin-crate boundary | `mathematical derivation` |
| **Pre-Genesis external license** | `OWE-05` (`ANA-000-PREGEN` / `dag/derivations/owe_05_occurrence_license/`) | Printed `OWE-05=OPEN` (`GEN-WDP-O01`..`O05` also `OPEN`) | `open bridge` |

---

## 2. Live Verification Receipts & Resolved Review Checks

1. **Deterministic assembly execution:** Two consecutive runs of `cargo run --offline --manifest-path code/rust/Cargo.toml -p engine_wdp --bin cosmos_assembly` exited `0` with identical stdout SHA-256 `E4F7DA489A3B2F50CB04703A05B209EB7568EDAD41BB6A2B9A63747C217CBFAC`. In the PR #1128 review hardening pass, the binary's exit gate was tightened to assert every executed join (foundation checks, `SheafGluingObstruction`, CODA/DDC/Prime/grant refusals, LGGR `composition_case`, F2 actor accept/refuse, swarm kernel accept/refuse, institution `sig_eq`, `FiniteQmContractV1` pin hash, `repair_steps == 1`, and `Layer8Fda` / collision invariants) fail-closed before exiting `0`.
2. **Consolidated intake provenance (`8719c7fdefbd94d23939c9a26d1910395d2e36c8`):** The `18,261`-path corpus snapshot (`17,047` distinct blobs across the 4 roots), `41`-node / `42`-link Star Map ontology, `12`-row claim/interface index, and ordered construction queues were consolidated into [`COSMOS_CONSTRUCTION_PLAN.md`](../../../fm/lean/AnomalonCosmos/TheTowerOfBabel/COSMOS_CONSTRUCTION_PLAN.md) and formalized in [`CosmosAssemblyGate.lean`](../../../fm/lean/AnomalonCosmos/TheLibraryOfBabel/CosmosAssemblyGate.lean), and the temporary source directory `experiments/grok_cosmos_intake/` was retired per explicit user instruction.
3. **Indefinite reconstruction certificate guard (`diag(1, -1)` vs. Witt `[[0, 1], [1, 0]]`):** `cargo test --offline --manifest-path code/rust/Cargo.toml -p engine_wdp --test reconstruction_certificate_guard` (`4 passed; 0 failed`) confirms that Toeplitz indefinite forms such as the Witt plane `[[0, 1], [1, 0]]` (`det = -1`, congruent to `diag(1, -1)`) are accepted, whereas literal non-Toeplitz `diag(1, -1)` is rejected with `Rejection::NotIsometric` under companion shift `T e_0 = e_1` (reconciled in [`ANA-004-WDP/README.md`](ANA-004-WDP/README.md#L262-L280)).
4. **Reconciled `lggr_derivations` path mapping:** `cargo test --offline --manifest-path code/rust/Cargo.toml -p lggr_derivations --lib` (`2 passed; 0 failed`, including `repo::tests::map_round_trips`) verifies `LGGR_ARCHIVE = LGGR_COSMOS_ARCHIVE = "atlas/papers/000_anomalon_cosmos/ANA-005-LGGR"` and `fm/lean/ProofChecks/DerivationSources/Lggr/` mapping.
5. **Swarm & self-update Lean contract build and axiom audit:** `lake -d fm/lean build WitnessedDifference.SwarmClaimLedgerContract WitnessedDifference.SelfUpdateAdoptionGate` (`23` jobs, Lean `v4.33.0`, `Init`-only) succeeded cleanly; `#print axioms` confirms all `48` public theorems (`24` + `24`) use only `{propext, Quot.sound}` (`15` axiom-free, `4` `[propext]`, `29` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorry`).
6. **Extended ledger and DAG/spine count reconciliation:** Added [`CLAIM_LEDGER.md` §4–§5](CLAIM_LEDGER.md) covering `ANA-005-LGGR` / `ANA-006-COGOPS` / `AC-06-03` and reconciling `4,802` canonical DAG nodes (`dag/derivation_dag.json` & `dag/taxonomy/summary.json`) against `3,401` explicit `codex_spine.json` assignments (`1,401` unsorted vs. `4,790` / `1,389` in historical `codex_spine.md`).

---

## 3. Open Frontier & Excluded Scope

- **`OWE-05` (`OPEN`):** Raw `<>` (`[0x3C, 0x3E]`) does not derive `(X, report, UniqueFibers)` without an external occurrence license.
- **`GEN-WDP-O01`..`O05` (`OPEN`):** External grant verification remains unavailable (`EXTERNAL_GRANT_VERIFIER_UNAVAILABLE`); `AuthorityEffect` remains `None`.
- **`lggr_derivations` & `ANA-005-LGGR` notes:** `code/rust/lggr/repo.rs` (`lggr_derivations --lib`) now passes `2/2` tests; remaining volume-count prose reconciliation across `ANA-005-LGGR/README.md` (which labels `omega_epk` at a legacy path) stays bounded to its own volume manifests.
- **Provider receipts (preserved digest in [`COSMOS_CONSTRUCTION_PLAN.md`](../../../fm/lean/AnomalonCosmos/TheTowerOfBabel/COSMOS_CONSTRUCTION_PLAN.md#L96-L116)):** Gemini (`gemini-3.5-flash-lite`), OpenRouter free (`nvidia/nemotron-3-ultra-550b-a55b:free`), and Fugu Max (`fugu-max`) returned HTTP 200; Fugu Ultra (`fugu-ultra-v2.0`) timed out on read (HTTP 0, empty response ID) and was left incomplete with no fabricated output. Model prose never discharges `OWE-05` or replaces deterministic checks.
