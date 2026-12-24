# Stage 29 computation, complexity and quantum circuits

TFQM's C1–C8 chain starts with supplied separated marks, rewriting rules and an unbounded supply of blanks. It represents a Turing machine configuration as a word. For a represented configuration, the machine halts exactly when rewriting reaches an irreducible word. TFQM then instantiates the machine with a compiled evaluator from Mathlib. The 44 records here preserve the terms of each result and the obligations for extending it. [Computation paper](../../29_computation/genesis_to_universal_computation.md) · [Complexity and circuits](../../../../atlas/ANA-670-MARK-TO-COMPUTATION/papers/from_first_mark_to_quantum_computing_frozen.md) · [Records and routes](computation.json)

## Proofs and open questions

For program code `c` and input `n`, `halts_iff_eval_dom` identifies halting of the fixed TM0 on the paired encoding with membership in the domain of `Nat.Partrec.Code.eval c n`. The related theorem `nfReach_not_computable` establishes undecidability of reaching some irreducible word from the encoded start. Both entries in the historical axiom report list `propext`, `Classical.choice` and `Quot.sound`. The extension to arbitrary encoded starting words in `encoded_instance_reduction` takes a `Primcodable` alphabet and a computable `startWord` map as terms. Recovering the evaluator's output value from a halted TM0 tape and deciding reachability to a particular fixed target are separate open questions. [Universal machine](../../../../lean4/GenesisCompUniv.lean) · [Conditional reduction](../../../../lean4/ComputationC7EncodedInstanceReduction.lean) · [Historical axiom report](../../evidence/axiom_reports/genesis_to_universal_computation.axioms.txt)

The complexity records add an encoding, a cost model and a resource bound. The quantum records introduce uniform circuits and an error budget. The source explicitly leaves P versus NP, fault tolerance for the supplied quantum model, and the NP–BQP relation open. Its 44 nodes comprise 18 marked `PROVED_LEAN`, eight conditional, eight open, four imported assumptions, three definitions and three computationally checked. [P versus NP](../../29_computation/tfq_2607_comp_p_vs_np_open.md) · [Fault tolerance](../../29_computation/tfq_2616_qc_fault_tolerance_open.md) · [NP and BQP](../../29_computation/tfq_2617_qc_np_bqp_relation_open.md)

## Finite Rust replay

The standalone test package uses Omega's byte-identical copy of TFQM's Rust implementation. The census changes one import to select that library. From the repository root, run the following command.

```text
cargo test --locked --offline -j 1 --manifest-path code/rust/tests/tfqm_genesis_tm/Cargo.toml -- --test-threads=1
```

All 18 unit tests passed. The additional census passed for all 6,561 two-state, two-symbol transition tables. It compares machine execution and word rewriting from a blank tape with a bound of 20 steps. A table still running at the bound has no eventual halting verdict from this check. [Rust implementation](../../../../code/rust/genesis_tm/genesis_tm.rs) · [Census](../../../../code/rust/tests/tfqm_genesis_tm/census.rs)

## Source and verification

The extract carries all 44 records and 44 routes incident on the selected nodes from TFQM revision `be848a5c3858ec1babe9201464bfc3cb66a2413a`. Nineteen additional node IDs occur at route boundaries. The source graph retains the UUIDs for the 13 editorial pages that omit them in print. Three pages display `OPEN` where their registry rows say `OPEN_OBLIGATION`. Both fields are preserved. Twelve pages now link to the relevant section of Omega's relocated complexity paper. Four links in the quantum-information overview point to their sources at the pinned TFQM revision. [Source mappings and link edits](computation.json)

The ten Lean files match their source blobs and contract hashes. The historical headline report lists 81 declarations across three modules. Seven archived replay receipts bind eight modules by SHA-256 and give axiom dependencies for 90 declarations. The two sets overlap. This transfer checked the files and evidence without starting Lean. The optional `TFQMComputation` target uses the existing Lean 4.35.0 project and its Mathlib lock. [Scoped Lake configuration](../../../../lean4/TfqmAuth/lakefile.toml)
