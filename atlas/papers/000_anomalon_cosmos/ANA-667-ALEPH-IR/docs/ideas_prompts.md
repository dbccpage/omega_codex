# Prompts to answer before implementing the blocked pieces of [ideas.md](aleph_ir_notes.md#source-ideas)

AuthorityEffect: None. Each question names one claim in `ideas_review_plan.md`. Answer in prose. An answer does not require writing the Rust core, harvesting Mathlib, or opening the sealed Hadamard answer key.

The next step after these questions is still to wait. Do not start the CEGAR crate, the ablation suites, or a full Mathlib build while any question is open.

## B1. Unexecuted crate paste

Claim: the verification notice in [ideas.md](aleph_ir_notes.md#source-ideas) records that `cargo test` was not executed on the pasted `aleph_ir` crate, and the arithmetically checked logarithm table is not that test run.

Question: Should a later slice treat that paste only as a sketch that must be rewritten after B2 and B5 are answered, or do you want the paste copied into a new crate and compiled unchanged before any field is edited?

## B2. Two shapes for the obstruction and escalation types

Claim: section 2 and the later `src/types.rs` paste in [ideas.md](aleph_ir_notes.md#source-ideas) disagree on `ObstructionWitness::Collision` image classes (`ClassId` versus `Option<ClassId>`), on `CompositionDefect` (two operation fields versus one), on `FiberEnrich` (`schema_id` versus `fiber_cardinality`), and on `CocycleWeaken` (two operations versus one). The same file also says `NodeId` is 64-bit in the loop text and defines it as `u32` in both structs, and the paste adds `receipt_hash` to `EpochReceipt` while section 2 does not. Section 1 calls that receipt signed, and neither struct has a signature.

Question: Which single field list is authoritative for `ObstructionWitness`, `EscalationAction`, `EpochReceipt`, and `NodeId`, and does "signed" mean a cryptographic signature with a named signer or only the SHA-256 receipt hash?

## B3. Pass bars without a harvest or one toolchain

Claim: section 4.3 of [ideas.md](aleph_ir_notes.md#source-ideas) sets an anti-memorization ratio bar (\(\rho \le 0.05\), refute above \(0.25\)), an MDL savings bar (at least 25% against Baselines 1 and 3), an OOD collision bar (at most 5.0 hard collisions per 1,000 steps), and NMI bars (at least 0.80 on Suites A and B, at least 0.65 on Suite C) for one 180,000-file `Expr` harvest. No such harvest is on disk, Mathlib is not a directory under `fm/lean/Math`, and Lean 4.33.0, 4.34.1, and 4.35.0 are three pins.

Question: Are those four numbers hypotheses to record after a future counted shard, or gates that block a shard? If they are gates, which root and which one toolchain define \(X_{\text{train}}\), and what is the denominator while Mathlib is still an unfetched pin?

## B4. The name `aleph_ir` and digest-by-depth

Claim: [ideas.md](aleph_ir_notes.md#source-ideas) names a Rust package `aleph_ir`, while `fm/aleph_ir` is already the Python digest package. Digest-by-depth keeps Mathlib outside the Aleph aggregate and does not replace that package with a crate that harvests Mathlib into one pipeline.

Question: What directory and Cargo package name should any later Rust refiner use so it does not occupy `fm/aleph_ir`, and do you confirm that Mathlib remains a supplied root whose modules enter Aleph only as absorbed constructions with a source remainder, never as an `import Mathlib` on `lean_lib Aleph`?

## B5. One MDL formula

Claim: section 3 of [ideas.md](aleph_ir_notes.md#source-ideas) calls \(L\) a two-part objective and displays three terms; it attributes \(\log_2\) to lookup tables while the later note uses Q60 squaring into Q16; it limits \(\lambda_{\text{fiber}}\) to \(\{0, 1\}\) while section 4.3 varies soft-probe thresholds; and the tie-break list omits `HardRefusal` even though the enum ranks it 5. It also states that at \(\lambda_{\text{fiber}} = 0\) the minimum is provably the Myhill–Nerode quotient.

Question: Which one expression for \(L\), which one \(\log_2\) algorithm, which set of \(\lambda_{\text{fiber}}\) values, and which tie-break tuple (including or excluding `HardRefusal`) should a later scorer implement, and is the Myhill–Nerode minimum a theorem you want proved on stated terms or a conjecture the scorer must not assume?

## B6. Which root the harvester may read

Claim: section 1 of [ideas.md](aleph_ir_notes.md#source-ideas) runs one elaborated-kernel harvester over an import DAG of about 180,000 files. The digest campaign's first typed shard is only the Lean 4.33.0 root targets `DitaTorus`, `Computation`, `BornObserver`, `NumberTheory`, `FiniteToContinuum`, and `PhaseKernels`, with `Mathlib.*` imports left external until someone asks for the Mathlib root.

Question: Is the first allowed harvest that Lean 4.33.0 shard, with every `Mathlib.*` import marked incomplete, or do you name a different package root and toolchain for the first `.olean` read? Name the root. Leave Mathlib unfetched unless your answer explicitly asks to fetch the existing pin.
