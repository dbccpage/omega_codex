# S3: selected AutoP core, proofs, and executable comparison

This slice adds a small executable Lean semantics beside the Rust AutoP
interpreter, a bounded adapter from compiled S2 programs into that core, and a
required gate comparing their executions. It retains the S2 profile and contract.

The scope was approved in [S3_PROPOSAL.md](../S3_PROPOSAL.md). The source baseline
is merged PR #107, revision
`a7b2c3c1a69cd6ae1c8796f8457135af201d3839`.
The unchanged S2 contract has LF-normalized SHA-256
`3cf6c0f6e9a3d81cc14d2157de35931c2e44ac643e67f823119ea388560fcb9b`.
The earlier Anomalon revisions remain historical references. No legacy project
is built or imported, and no historical receipt or manifest is rewritten.

## What is implemented

[coverage.json](coverage.json) maps each construct to its proofs, executable
comparison, and remaining bridge. The core covers bounded scalars, nominal IDs
and enums, flat records and immutable entities, finite relations of flat rows,
and optional rows. It includes variables, fields, checked arithmetic,
comparisons, short-circuit logic, conditionals, bindings, selection, projection,
equijoin, union, count, sum, and minimum by a distinguishing scalar tuple.

[The adapter](../../../../../code/rust/autop_s2/src/formal.rs) expands acyclic calls
to nameless bindings and reports unsupported shapes explicitly. It does not
issue observations or alter ordinary S2 evaluation. In particular, nested values
and the existing `Stats` result packaging remain valid S2 programs outside this
formal coverage. Export limits are 32,768 emitted nodes and a conservative 1 MiB
serialized-subtree charge.

[The Lean modules](../../../../../code/rust/autop_s2/lean/AutoPFiniteCore.lean) are
owned alongside this interpreter; they do not add an Atlas or DAG mathematical
claim. The independent executable consumes a bounded JSON-lines core format.
Core checking and evaluation use expression-depth fuel capped at 512 through
that interface. Relation width does not consume depth fuel. JSON/AST depth and
byte limits are separately enforced. These limits are not Rust's cumulative
work budget, observation price, reserved edit price, or elapsed time.

## Actual proof boundary

[lean_receipt.json](lean_receipt.json) contains the exact printed statements and
axiom dependencies of every authored theorem, plus LF-normalized hashes of the
local Lean import closure, Rust implementation/tests, contracts and build/gate
configuration. It records Lean 4.33.0. Normal verification compares a freshly
generated receipt with this file; it never silently refreshes evidence.

The decisive statements are:

- `checker_sound`: an accepted core expression has a derivation in the
  separately declared typing relation. `execute_success_typed`: a successful
  closed execution has that expression type and its erased result satisfies
  `ValueTyped`. The evaluator constructs bounded typed values; it does not run
  an arbitrary untyped evaluator and assume an external preservation oracle.
- `query_execution` and `join_execution` connect the actual evaluator helpers
  to canonicalized finite images, assuming successful predicate evaluation and
  successful projection for selected rows. Membership theorems give exactly
  the selected input witnesses. Canonicalization removes duplicate rows and
  preserves membership; union membership is disjunction.
- `sequential_sum_value` connects successful, left-to-right checked accumulation
  with the mathematical sum of successful key values. Its result type bounds
  the value below 2^64. Count gives input length. Empty count/sum are zero and
  empty minimum is None. A successful returned minimum belongs to the input,
  has a least lexicographic key, and all input keys are pairwise distinct.
- `receiver_lowering` and `receiver_value_preservation` equate the two core
  binding constructors and their execution at equal core fuel. The pure core
  has no observation constructor; its trace is empty and read price is zero.
- `preparation_preserves` keeps the entire board, passed offer list and prices,
  and budget unchanged. `evidence_binding` requires matching context fields,
  an offered instrument/price, and membership in the supplied issued ledger.
  `finite_repair_correct` and `accepted_repair_bound_and_minimum` reuse the
  existing C5 finite minimum-edit specification.

C5 compares permitted edit masks on the supplied five-edge board, priced by
Hamming edit count, that restore exact vertex-label consistency. Minimum by a
query key compares only the supplied finite relation under that key order.

The allowed axiom dependencies are `propext` and `Quot.sound`; the receipt
reports each declaration's actual subset. The audit rejects new axioms,
`sorry`, unsafe/partial declarations, and unexpected axiom dependencies.

The operational JSON entry point `AutoPFinite.Wire.line` additionally depends
on `Classical.choice` through Lean's standard JSON implementation. Its exact
dependencies are recorded separately in the receipt. Transport is built as
the Lean artifacts of the `AutoPFiniteCensus` executable target and run with
`lean --run`, outside the proof library; none of the 49
authored theorem dependencies includes `Classical.choice`. The existing
environment-wide axiom policy for proof libraries is unchanged. The CLI's
global `main` is likewise kept out of the imported proof-library inventory.
Native C compilation is not required by the gate.
The transport implementation lives in that executable module so Lake tracks
all of its imports from an empty build directory. A clean build and replay of
the complete comparison stream are included in the final evidence.

The proof does **not** establish correctness of the complete Rust compiler,
source parser, JSON parser, serializer, function table or call expansion.
The core checker receives the expanded entry expression, rather than checking
a Rust function table. This is the explicit narrowing of the proposal's type
preservation target; the separate Rust-to-core bridge is exercised by real
executions, not admitted as a theorem. Primitive type preservation alone also
does not imply the right arithmetic/query value; the semantic theorems and
comparison address that separately.

Relations in an arbitrary typed Lean environment are lists. Canonical
constructors/query operations have no-duplicate and membership theorems; no
universal theorem that every arbitrary typed environment is already canonical
is claimed. Explicit key guards execute and are tested; their named theorem
states that successful rows are unchanged. General progress/minimum existence,
exact Rust cost preservation, and all machine-code behavior remain open.

The C5 authority's hidden completion and issued-reading ledger are supplied
model inputs. The boundary theorem does not derive a hidden state from physical
measurement. Digests are compared strings, without an injectivity assumption.
The Rust S1 bridge, source renderer/parser, and real receipt serialization are
tested separately. Ordinary `Evaluated` results retain their S2 evidence status.

## Reproducible checks

The PR #115 review integrates main and checks the current source closure against
`review/lean_receipt.json`. The original `lean_receipt.json` remains the earlier
record. See [the review report](review/REVIEW.md) for findings and merge checks.

From the repository root:

```powershell
cargo build --offline --manifest-path code/rust/Cargo.toml --workspace
cargo test --offline --manifest-path code/rust/Cargo.toml --workspace
cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_autop_s1 -- --include-ignored
cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_autop_s2
cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_autop_s2 --test s3_conformance -- --include-ignored --test-threads=1
lake build
```

The required `autop_s3` gate builds its own scoped Lean target first, including
the wire executable. It explicitly enables the ignored Lean integration test;
ordinary workspace testing alone does not run that test. It also checks the
source-bound theorem receipt and ten semantic definition mutations. Mutants
must fail in the targeted theorem, not at an unknown identifier, missing module,
or syntax error. Each has a recorded concrete counterexample.

The comparison starts with AutoP text, runs the S2 parser and normalizer,
exports the selected core, executes Lean independently, and compares Rust
values or specified error categories. Its corpus includes:

- All 16 relations on the four Pair rows, and all 256 ordered relation pairs;
  selection, projection collisions, union, join, count, sum and minimum.
- The 32 board/offer receiver inputs, each in three equivalent source forms;
  nominal identity versus snapshot equality, reordered fields/rows,
  conflicting keys, duplicate minimum keys, and hygienic nested calls.
- Nat64 maximum, overflow/underflow, short-circuiting and dead branches,
  invalid types, checked Bits4/EdgeMask bounds, empty inputs, a 513-row input,
  an explicit core fuel stop, unsupported shapes and bounded expansion.
- All 2,048 agreed C5 offer-subset/price/hidden-value cases, with saved receipt
  serialization and parsing before verification. An independent vertex-label
  enumeration supplies minimum edit sets; Lean independently checks the finite
  repair predicate. Empty and uninformative-only offer sets issue no reads.
- Context/reading mutations, wrong-board offers and conflicting instrument
  prices, plus changed filter, join field, projection and receiver expressions.
  Existing S2 tests retain resealed certificate/source/input/request attacks
  and public CLI saved-receipt checks.

During development this comparison exposed a Lean reference error-ordering
mismatch: later aggregate keys were evaluated after Rust had already stopped on
overflow or refused a duplicate minimum key. The reference now evaluates keys
sequentially and stops at the same earlier fault on those cases. A join-mutant
witness initially masked the changed field; it now distinguishes that error.
These are fixes to new S3 code/test data, not changes to S2 semantics.

Integration also updates the existing environment census to resolve each
library's declared `srcDir`, so it finds the S3 sources and correctly recognizes
the import-only core aggregator. The live full-library census is run after
this change; transport dependencies are audited separately as described above.

Fresh verification results, corpus counts, elapsed time, evidence sizes, ignored
tests and the final theorem audit are recorded in [RESULTS.md](RESULTS.md) and
[results.json](results.json). The declared finite families are bounded evidence;
they are not an exhaustive equivalence proof or a performance benchmark.

## Review boundary

S3 provides a checked semantic reference and a falsifiable comparison route.
It establishes no mathematical novelty, physical authority, speed advantage,
or NVIDIA comparison. Hardware and swarm experiments remain later slices.
S4 is implemented separately in PR #119 and has its own review and physical
acceptance boundary.

