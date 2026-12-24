# TFQM Stage 03 finite obstruction

TFQM commit `be848a5c3858ec1babe9201464bfc3cb66a2413a` contains nine Stage 03 source nodes. All nine identifiers already occur in Omega at `c9665e6c62639af8194830772e49c2aa2526c7df`. The inventory used Omega baseline `5496a1e2`. At the newer baseline the Wave 1 manifest and the existing projection-obstruction Lean and Rust source directories have identical Git trees to the inventory baseline. The two graphs attach different statements to the shared identifiers. [Source DAG](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/dag/derivation_dag.json)

## TFQ-0003 on two declared complexes

The feasible repairs are integer potentials on the vertices. The cost is the sum of absolute edge residuals with unit weight on each edge. On the filled triangle the oriented edges are 01, 12 and 02. Clearing the first two edges attains the absolute face charge. On the unfilled four-cycle the edges follow 01, 12, 23 and 30. Concentrating the circulation on one edge attains its absolute value. There are no faces on this second complex, so its closure charge is zero. [Source derivation](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/dag/derivations/independent/tfq-0003.md)

| Case | Minimum edge mass | Closure charge | TFQM ratio pair |
|---|---:|---:|---|
| Filled triangle, cochain (1, 1, 0) | 2 | 2 | (2, 2) |
| Filled triangle, zero cochain | 0 | 0 | (0, 1) |
| Unfilled four-cycle, cochain (1, 0, 0, 0) | 1 | 0 | (0, 1) |
| Direct call with zero mass and positive charge | 0 | 1 | Refused |

The last row tests the ratio function's boundary. Both complexes exclude that pair for actual cochains. The existing gamma-reconciliation checker has another contract that refuses every zero denominator. Callers of the new Rust signature can retain TFQM's unreduced pair, including the distinction between a zero mass and a positive mass with zero charge in the signature fields.

The [two-complex Lean module](../../../../fm/lean/Math/ProjectionObstruction/DualWitness/ZeroGap/TwoComplexes.lean) has the exact bytes of TFQM's `lean4/FiniteObstructionTwoComplexes.lean` (Git blob `4fc7d6310a63b3bbf5fff1c24225bfae64beeb35`, SHA-256 `fab5ba8bcf2f450486ea9412108f9ff6c6fa9d0960d9358ead3d266f0cce8ff3`). The existing umbrella imports it. Its `phi1_lower` and `phi1_attained` give the triangle minimum over all integer gauges. `equiv_iff_d1` classifies its quotient by face charge. `phi1Cycle_lower` and `phi1Cycle_attained` give the cycle minimum. The cycle sample has nonzero circulation and zero face charge. The destination's older `triangleSystem` example (in the `ProjectionObstruction.DualWitness` namespace) uses the opposite orientation on the third edge and defect (1, 0, 0). The new module supplies the two numerical examples and the ratio behavior independently of that certificate. The general Genesis-to-obstruction derivation remains open. [Pinned source proof](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/FiniteObstructionTwoComplexes.lean)

The [Rust signature](../../../../code/rust/po/finite_signature.rs) uses arbitrary-precision integers. Its [parity tests](../../../../code/rust/tests/port/po/finite_signature.rs) reorder the triangle edges and reverse 30 when using Omega's sorted cycle edges. They compare against the existing exact rational solver, its dual certificate verifier, and an independently constructed face matrix. Integer attainment in Lean supplies the integer upper bound. The verified rational lower bound also bounds the integer gauges. This slice uses the existing kernel and introduces no Anomalon crate dependency.

| Replay at the destination | Observed result |
|---|---|
| `lake build ProjectionObstruction` with Lean 4.33.0 | Umbrella and two-complex module built |
| `#print axioms` on all 38 theorem declarations | 14 use no axioms, 9 use only `propext`, 15 use `propext` and `Quot.sound` |
| Direct Lean evaluation of the four table rows | All four outputs agreed with the table |
| `cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test port_po` | 84 passed, including both TFQM tests |
| Original TFQM independent checker at the source pin | 913 conditions, zero failures |

The [destination replay receipt](two_complexes_replay.json) records the source digest, each theorem's axiom list, and the four Lean evaluations. To reproduce the census, import `ProjectionObstruction.DualWitness.ZeroGap.TwoComplexes` and run `#print axioms FiniteObstructionTwoComplexes.<name>` for each name under `axioms_by_theorem`.

The source checker enumerates bounded repair boxes. The Lean inequalities quantify over every integer vertex gauge. The current TFQ-0003 claim binds both optima to the native two-complex receipt. The ZeroGap receipt remains the evidence for its separate unit-defect triangle. [Native receipt](../../../v2/receipts/genesis_evidence_review/two_complexes_lean.json) [Original checker](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/dag/derivations/independent/checks/tfq-0003.py)

## Other shared Stage 03 identifiers

### TFQ-0319 and the sealed receipt

The [source proof in Omega](../../../../fm/lean/Math/ProjectionObstruction/Factorization/AuthorizationBoundary/TwoMarkCoboundary.lean) has SHA-256 `b18b6e3821c38e9aecf10da4c372c926bfad6b7bb43ef8cd11587220e966ec25`. It preserves the eleven declarations in TFQM's `lean4/TwoMarkCoboundary.lean` at the source pin above. The seven nibbles encode `3100c4e`. Pairing the same receipt and green bit with each function from two marks to two marks gives edge coboundaries 0, 1, 1 and 0 in map-index order. [Pinned source](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/TwoMarkCoboundary.lean)

The [Omega adapter](../../../../lean4/ProjectionObstruction/Factorization/AuthorizationBoundary/TwoMarkReport.lean) instantiates `no_report_decision` with the receipt projection and edge readout. Map indices 0 and 1 witness that no function of the receipt alone recovers the edge bit on every pairing. Reading the supplied index recovers it on all pairings. Lean 4.33.0 built all eleven source theorems and both adapter theorems. Each depends only on `propext`. Replay with `lake build +ProjectionObstruction.Factorization.AuthorizationBoundary.TwoMarkReport`.

The [Rust fixture](../../../../code/rust/tests/port/po/two_mark_receipt.rs) calls Omega's existing descent checker. It finds exactly four conflicting unordered pairs when only the receipt is visible, and zero when the index is visible. All 85 tests in `port_po` passed. TFQM's independent checker passed 58 conditions. The certified term map from the sealed Genesis derivation remains open. [Source checker](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/dag/derivations/03_finite_obstruction/checks/tfq-0319.py)

### TFQ-0323 through TFQ-0325 and report fibers

Seven TFQM modules supply the proofs cited by these three records and their transitive imports. The destination keeps `ProjectionFiber.Core` and the six source namespaces. `Core.lean` is byte-identical. The six other files change only import paths so that TFQM's modules resolve inside Omega's existing `ProjectionObstruction` library. The [replay receipt](projection_fibers_replay.json) lists the paths, both source digests for each pair, and the result of `#print axioms` for each of the 84 theorems.

| Source record | Terms and checked result |
|---|---|
| TFQ-0323 | Two states define the same fiber-quotient class exactly when their reports agree. A supplied section gives an inverse from reports to classes. Two distinct sections of the first projection on `Bool × Bool` induce the same map to classes. The section itself cannot be recovered from that map. |
| TFQ-0324 | With a section, a unique total dynamics on reports agrees with the original dynamics exactly when the projected next state is constant on every fiber. Without a section, agreement determines the map on the image. The source gives two total extensions of the same dynamics on a proper image. |
| TFQ-0325 | A hidden-bit toggle carries a selected point away from its representative while preserving the visible report. The endpoints differ under equality and agree under the fiber relation. This supplies the finite residual example cited by TFQM. The bridge between the candidate walk and Paper 0 remains open. |

Lean 4.33.0 checked the seven modules through `lake build ProjectionObstruction`. Of the 84 theorems, 69 use no axioms, six use only `Quot.sound`, and nine use `Quot.sound` and `propext`. The [Rust checks](../../../../code/rust/tests/port/po/projection_fibers.rs) compare Omega's existing fiber-collision checker to direct enumeration of every map on reports. On the four-state carrier they exhaust all 256 dynamics and all four sections. Exactly 64 dynamics have a unique total report map. The hidden toggle, hidden-bit leak, and two extensions off a proper image are separately exercised.

These comparisons preserve the source DAG statuses and the destination's existing registrations.

| ID | TFQM status and scope | Omega entry and remaining work |
|---|---|---|
| TFQ-0319 | OPEN. A certified term map from the sealed record into the candidate carrier. | The source witness and its receipt-projection obstruction replay locally as described above. Selecting a carrier map still requires extra terms. |
| TFQ-0320 | SOURCE_RECORD. A witnessed pair of distinct marks precedes any choice of quotient or gauge. | Omega's artifact is the dual-witness triangle certificate. Track the raw-distinction record separately. |
| TFQ-0321 | OPEN. Declared zero laws and correspondence to the shared primitive-difference kernel. | `ZeroGap` supplies an arithmetic identity. Correspondence between the two kernel presentations remains open. |
| TFQ-0322 | OPEN. Carrier, comparison, residual and gauge are additional data. The host census remains open. | `DiscreteCoordinateL1` supplies norm counterexamples. Review which hosts and extra data those examples cover. |
| TFQ-0323 | SOURCE_RECORD. A report, its fibers and a chosen section are distinct data. | The two source fiber modules replay the quotient equivalence and its section witnesses. |
| TFQ-0324 | SOURCE_RECORD. A fiber-preserving descended map and a map obtained by selection have different premises. | The selection and unique-descent theorems replay with their original premises. |
| TFQ-0325 | OPEN. The candidate walk leaves the import of the Paper 0 authorization boundary open. | The escape-residual module replays. A bridge from the candidate walk still needs a term map. |
| TFQ-0326 | OPEN. The finite cochain quotient and observer terms precede the obstruction host. | Omega records a weak-duality interface. The two examples above do not supply the Genesis bridge or the general host construction. |
