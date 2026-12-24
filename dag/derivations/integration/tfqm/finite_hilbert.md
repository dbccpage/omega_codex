# Stage 09 finite Hilbert records

Stage 09 collects finite results about states, effects and operators alongside the additional terms needed for a Hilbert-space interpretation. TFQM records six source records, seven open obligations and two gaps in the stage registry. Eight of the 15 records have nodes in the finite-Hilbert stage. The other seven refer to 11 existing nodes in the L1-to-L2 and finite-QM-core stages. The extract preserves those references, the eight local nodes, all eight incident routes and their four outside inputs. [Stage extract](finite_hilbert.json) · [Finite Hilbert boundary paper](../../09_finite_hilbert/sources/qm_122_finite_hilbert_boundary_from_primitive_difference.md)

## What the operator check establishes

TFQ-0313 gives two endomorphisms of the 16-element module `(ℤ/4ℤ)²`. They act by `A(x,y) = (y,0)` and `B(x,y) = (0,x)`. Their commutator is the diagonal matrix with entries 1 and 3. The two compositions already differ on `(1,0)`. A separate diagonal pair commutes. The original checker passed 722 conditions. The Rust port checks both actions and compositions on all 16 vectors, additivity on all 256 ordered pairs, and homogeneity for all four scalars. The broader operator-algebra obligation remains open. [Source record](../../09_finite_hilbert/tfq_0313_operator_algebra_shadow_slot_is_still_a_stub.md) · [Independent derivation](../../independent/tfq-0313.md) · [Rust port](../../../../code/rust/tests/tfqm_finite_hilbert/z4_operator.rs)

The checker contract records the earlier filename `checks/independent/tfq-0313.py`. Its SHA-256 matches the checker in the pinned Stage 09 directory. [Archived checker contract](../../09_finite_hilbert/checks/tfq-0313.contract.score.yaml) · [Pinned source checker](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/dag/derivations/09_finite_hilbert/checks/tfq-0313.py)

The existing Rust density example checks a fixed two-by-two trace-one matrix with determinant `2/9` and purity `5/9`. The suite also exercises malformed integer tokens and the rejection of invalid matrix inputs. The diagonal population data leave the off-diagonal coherences undetermined. All nine density tests, nine integer-token tests and two operator tests passed in a locked offline run with one Cargo job. [Density implementation](../../../../code/rust/sciences/physics/quantum_physics/verification/campaigns/density_matrix.rs) · [Population and coherence record](../../09_finite_hilbert/tfq_0289_diagonal_density_with_coherences_unfixed.md)

```text
cargo test --locked --offline -j 1 --manifest-path code/rust/tests/tfqm_finite_hilbert/Cargo.toml -- --test-threads=1
```

## Source and proof evidence

The transfer includes all 15 record pages, four supporting papers and the historical Atlas claim ledger linked by the papers. The source revision is `be848a5c3858ec1babe9201464bfc3cb66a2413a`. The extract records original and destination blobs and each link edit. Where a page gives only an external digest or says the source is unlocated, the displayed citation stays on the page as text. The original graph payload retains the historical evidence identifiers. [Atlas claim ledger](../../../../atlas/archive/finite_quantum_mechanics/claims/claim_ledger.yaml)

The eight Lean files cited by the registry require 21 local modules in total. All 21 source files match their contract hashes. The selected archived receipts bind 14 modules by SHA-256. For TFQ-0313, the recorded Lean 4.35.0 run reports `propext` for each of its 22 cited declarations. The standalone project retains the TFQM Mathlib package pins. This transfer checked the evidence without launching Lean. [Operator source](../../../../fm/lean/Math/Algebra/Z4ModuleOperatorAlgebra.lean) · [Operator replay](../../evidence/lean_receipts/campaign_tfq-0313_lean_replay.json) · [Lake configuration](../../../../lean4/TfqmFiniteHilbert/lakefile.toml)
