# When can noisy computation sustain its own repair?

The 14 QCV records in TFQM’s computation stage ask whether repair can keep up with the noise and overhead it introduces. Their graph has seven Lean-proved nodes, two definitions, two imported results, one conditional certificate and two open questions. The extract preserves each record’s governing obligation, UUID and status, along with all 14 routes and their six external inputs. Stage 28’s open Majorana locality node is among the inputs to the open physical-satisfiability question. [Source manuscript](../../29_computation/quantum_computation_self_obstruction.md) · [Records, routes and evidence map](computation_viability.json)

## What the certificate supplies

For a nonnegative initial backlog, gain below one, positive repair efficiency and sufficient fresh supply, the queue has bounded backlog. Suppose also that errors are nonnegative, each repair level obeys the stated squaring recurrence, coefficients are bounded by $C$, and $\max(C,1)p_0<1$. The certificate then gives, for every rational workload $L\geq 0$ and tolerance $\varepsilon>0$, a level $k$ with $Lp_k\leq\varepsilon$. Whether a physical device supplies these terms simultaneously remains open. [Lean statement](../../../../lean4/NoisyComputationViabilityCertificate.lean) · [Physical-satisfiability record](../../29_computation/tfq_1326_qcv_physical_satisfiability_open.md)

All seven cited Lean modules and their source companions match the pinned TFQM blobs. Three replay receipts match their modules by SHA-256. For the other four, the historical declaration report supplies the named axiom lists. All 92 Lean citations in the graph can be traced to an axiom list. Both the nonnegative-initial-backlog certificate and its explicit-level version use `propext`, `Classical.choice` and `Quot.sound` according to their receipt. This migration checked source bytes, imports and reported axiom lists without running Lean. [Certificate receipt](../../evidence/lean_receipts/campaign_qcv-conditional-viability-certificate_lean_replay.json) · [Declaration report](../../evidence/axiom_reports/quantum_computation_self_obstruction_axioms.txt)

## Replaying the finite examples

The existing Rust campaign supplies 23 exact-arithmetic tests for backlog regimes, supply thresholds, concatenation overhead, finite noisy histories and squared-distance contraction. The test manifest compiles the original imported file directly. All 23 passed in a locked offline run with one build job. [Rust campaign](../../../../code/rust/sciences/physics/quantum_physics/verification/campaigns/qc_self_obstruction.rs) · [Test manifest](../../../../code/rust/tests/tfqm_qc_viability/Cargo.toml)

```powershell
cargo test --offline --locked --jobs 1 --manifest-path code/rust/tests/tfqm_qc_viability/Cargo.toml -- --test-threads=1
```
