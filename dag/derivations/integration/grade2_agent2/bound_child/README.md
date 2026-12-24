# OWE-6099 on the caller of a child replay

DER-26099 proves the controller's branch trichotomy. Its foreign-child fixture calls the historical controller with problem B and a valid extension packet for problem A. The source checks the packet against A and returns a proposal to B. DER-36099 adds one term for that handoff. The complete parent of each independently accepted packet must equal the actual caller. [Historical verdicts](../controller-fixtures.json) · [Original contract](../contracts.md)

| Declared search | Historical controller | Corrected controller |
| --- | --- | --- |
| Caller A, accepted child of A, same-level search complete | Proposal | Proposal carrying A's receipt |
| Caller B, same accepted child of A, child search incomplete | Proposal | `INCOMPLETE_SEARCH_EVIDENCE` |
| Caller A, only a foreign child, both searches complete and all IDs accounted for | Proposal | `NO_ADMISSIBLE_RESPONSE` |

The [controller](controller.py) validates the caller, checks that the exact packet and its accepted receipt replay, then compares the packet's full parent with the caller by value. The comparison includes the primitive carrier and observer presentation. The source controller still sees every declared candidate when it checks search exhaustion. A surviving same-level repair takes priority. A mixed child family contributes only matching receipts, in the source's first-occurrence order.

The [Lean proof](../../../../../fm/lean/Derivations/GradeTwo/CallerBoundChild.lean) takes independent accepted-pair replay as an input and models full parent values with decidable equality. On the list of distinct decoded packets, it proves the acceptance equivalence, refusal of every foreign child, and an exact membership characterization for the list of emitted receipt IDs. Its final theorem characterizes a proposal in the existing terminal model by valid agreeing inputs, active demand, no surviving repair, complete same-level search, a replayed child of this caller, and the exact output list. The first two declarations use `propext`. The latter two also use `Quot.sound`. The concrete replay checks the source's packet evaluation, duplicate handling, and search records. [Lean 4.33.0 receipt](receipt.json)

Run the [replay](replay.py) from the Codex repository root with a local PFP Git checkout containing the pinned revision. It reads the bridge and its three dependencies directly from the pinned Git objects. The temporary package exposes the original canonical serializer under its original name so that packet digests use the source types. This avoids an unrelated wire-codec import in the legacy package initializer. [Pinned bridge source](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/8050c66900899771766f33e8f5fdd200b7dd9120/pfp/infrastructure/adapters/retained_profile_cec_bridge.py)

```text
python -B -O dag/derivations/integration/grade2_agent2/bound_child/replay.py PATH_TO_PFP
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module GradeTwo.CallerBoundChild --verify-receipt
```
