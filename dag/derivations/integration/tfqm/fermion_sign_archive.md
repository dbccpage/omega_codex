# The fermion sign on finite graphs

The seven-file Atlas packet carries the paper, its 28-row claim ledger, change log, references, Rust replay and Lean proof source. Its path and Git tree match TFQM revision `be848a5c3858ec1babe9201464bfc3cb66a2413a` byte for byte. The tree is `4f8bf0bfd9b3467de3bdab682f70058163daaeba`. [Omega archive](../../../../atlas/archive/fermion_sign_on_finite_graphs/README.md) · [Pinned TFQM archive](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/archive/fermion_sign_on_finite_graphs)

[Stage 26 derivation records and routes](../../26_fsp/README.md)

## Finite replay

The packet's standalone Rust command passed all 26 checks with rustc 1.99.0. On the four-site breakup fixture the enumeration found 1,296 configurations, including 192 negative ones. Their signed sum is 912, also obtained from the transfer trace. The determinant pairing held on all 256 auxiliary fields of the half-filled ring. The doped-ring field at mask 15721 and the frustrated-triangle field at mask 1281 each gave opposite determinant signs. These checks concern the named finite models. Efficient sampling remains open in the source DAG. [Replay source and command](../../../../atlas/archive/fermion_sign_on_finite_graphs/README.md)

The archived Lean file states that a sign-reversing map which permutes a finite list makes its integer sum zero. For the specified breakup graphs it proves equality of the signed and reduced sums, and nonnegativity of the signed sum. TFQM reports a Lean 4.35.0 check and lists `propext`, `Quot.sound` and, for `signed_sum_nonneg`, `Classical.choice`. This transfer verified the source blob and used that historical report without running Lean. [Proof source](../../../../atlas/archive/fermion_sign_on_finite_graphs/lean4/FermionSignOrbits.lean) · [Source report](../../../../atlas/archive/fermion_sign_on_finite_graphs/references.md)

## Reading the evidence

All 41 rows of the paper's stage-reference table match the pinned TFQM DAG on identifier, status and cited Lean and Rust references. The ledger separately identifies FSG-26 as an algebraic observation and FSG-27 as a floating-point observation. Both lack a graph record. The author's question about the scope of the hinge-lineon computation remains open. [Claim ledger](../../../../atlas/archive/fermion_sign_on_finite_graphs/fermion_sign_on_finite_graphs_claim_ledger.md) · [TFQM DAG](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/dag/derivation_dag.json)

The references page uses paths relative to TFQM for evidence outside the packet. Two of its four cited Rust files already have byte-identical Omega copies. The two integration tests and the older model definitions can be read at their pinned source paths. [Jordan–Wigner test](../../../../code/rust/src/tfqm_import/fsp/tests/jordan_wigner_hop_sign.rs) · [Lineon model](../../../../code/rust/src/tfqm_import/fsp/foliated_fracton_lineon.rs) · [Euler paths test](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/code/rust/tests/fsp_euler_paths.rs) · [Lineon test](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/code/rust/tests/foliated_fracton_lineon_test.rs) · [Earlier TFQM model collections](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/archive/papers/core)

[Lean sources and axiom coverage for the 41 fermion-sign stage records](fermion_sign_lean.md)
