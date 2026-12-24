# Twenty grade-one source readouts

These were the first 20 open, ready rows in Agent 4's grade-one worksheet after its first two batches. Each row has a named Lean theorem, a DAG owner, a source path and the result checked on that source's terms. [Target-to-proof table](results.tsv) · [Lean statements](../../../../fm/lean/Derivations/Reasoning/SourceReadouts.lean) · [Source-bound receipt and dependencies](SourceReadouts.json)

The square graph in OWE-4855 has four cyclic edges with coefficients in F₂ and no two-cells. The proof constructs a vertex potential for each even-parity difference and shows every coboundary has even parity. Both parity classes have explicit representatives. In OWE-4962 the four-edge cochain has observations 2, −3, 5 and 7. The proof quantifies over all four integer vertex potentials. Replacing the direct reading 7 by 4 lowers the minimum from 3 to 0 by changing the input.

OWE-4930 specializes the policy to the source's two data with no prior requests or informative observations. OWE-4933 uses the checklist's recorded counts. Nine reported minima pass because the predicate checks positivity of both counts and completion on a nonempty declared domain. Three additional Lean statements exercise the archived types directly for list-relative exhaustion, the boundary decision on all sixteen rows, and the terminal packet with the empty repair system. [Archived-definition checks](../../../../lean4/DerivationSources/Integration/Agent4SourceReadouts/Legacy/SourceChecks.lean)

The triangle pairing, Gaussian-integer fibre, token erasure, support projection and graph response results reuse the source theorems on their original carriers. The graph statement also proves that each emitted response preserves the refusal, licence and halt fields. A supplied attachment grows the stores only on a live, well-formed state with the parent present. For the Cabello comparison, the diagonal state already fails ray 17. The comparison matrix passes every listed ray and has a negative quadratic value on another vector.

## Replay

Run these commands from the repository root with the pinned toolchain.

```sh
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module Reasoning.SourceReadouts --verify-receipt
packet=dag/derivations/integration/agent4_source_readouts/legacy
lake -f "$packet/lakefile.toml" build WorldLiftExhaustion PrimitiveTerminalPacket
lake -f "$packet/lakefile.toml" env lean "$packet/SourceChecks.lean"
```
