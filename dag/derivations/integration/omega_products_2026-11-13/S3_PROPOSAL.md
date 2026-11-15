# S3 proposal: preservation and evidence for a selected AutoP core

Status at preparation: **proposed for agreement; no S3 implementation**. Prepared after PR
#107 merged at `a7b2c3c1a69cd6ae1c8796f8457135af201d3839`. This is the S3 allowance in
[EXPERIMENTS.md](EXPERIMENTS.md): at most 52 engineering hours, including about
6 hours of user review. It is a scope ceiling, not a delivery forecast.

The user subsequently approved this selected core and authorized implementation,
checks, commit, push and a PR. The proposal below remains the planning record;
see [the S3 implementation report](s3/README.md) for actual statements, checks,
and limits. This agreement does not authorize S4.

The intended result is a small Lean model with proofs of typing, finite-query
meaning, receiver lowering, and the public C5 boundary, plus an independent
comparison with the executable Rust language. Its coverage must be explicit:
a proof about this core does not prove the complete Rust compiler or parser.

## Sources and dependencies

- Start from the merged `omega.finite.v1` implementation and
  [contract](../../../../code/rust/autop_s2/contract.json), whose LF-normalized
  SHA-256 is `3cf6c0f6e9a3d81cc14d2157de35931c2e44ac643e67f823119ea388560fcb9b`.
  Its `syntax.rs`, `types.rs`, `eval.rs`, `value.rs`, and `bridge.rs` define the
  engineering behavior to compare, rather than supplying a proof of it.
- Use [LANGUAGE.md](LANGUAGE.md), the agreed [S2 proposal](S2_PROPOSAL.md), and
  the [S2 review](s2/review/REPORT.md) with its final
  [integration results](s2/review/INTEGRATION.md). S2's ordinary saved-receipt
  failure is a concrete reason to test the full serialization path.
- Reuse the unchanged S1 contract/checker and
  `lean4/AutoPHiddenChordCensus.lean`. DER-342, DER-338, and DER-339 and their
  `WitnessedDifference/{EditableChordSquare,HiddenChordSquare,PricedHiddenChordSquare}`
  modules provide the existing finite C5 mathematics. They do not establish
  the correctness of an AutoP parser, compiler, or observation service.
- Lean remains pinned to 4.33.0, using core only; Rust remains in `code/rust`.
  No new legacy import, legacy build, hardware, or paid service is needed.
  Earlier Anomalon source pins remain historical references, not dependencies
  of the proposed proof.

## Assumptions for agreement

1. The language semantics are supplied engineering definitions. This slice
   does not derive ordinary computation or a logic from `<>`.
2. Values are immutable. `Nat64` uses checked arithmetic with the mathematical
   range `0 <= n < 2^64`; overflow and underflow stop. Entity IDs and enums
   retain their nominal types. Entity snapshots include version and state.
3. Relations are finite sets of flat rows. Headings, field names, scalar
   types, enum order, and explicit keys are supplied. Identical rows coalesce;
   conflicting keys refuse. No NULL, bag semantics, or implicit row order.
4. A capability is host supplied, bound to an immutable board/version, and
   unavailable to pure programs. Its issued-reading ledger is a trusted input
   to evidence checks. Neither a hash nor a type establishes physical origin.
5. Core evaluator fuel, Rust work counters, observation price, reserved edit
   price, and elapsed time remain separate. Theorems about successful values
   do not imply equal total work or equal stop thresholds in two implementations.
6. Context binding establishes equality of the compared fields and digests.
   Digest equality is not assumed to imply equality of arbitrary source/input
   bytes; no collision-freedom axiom is introduced.

## The coverage boundary

Use an explicit coverage manifest within the existing profile, not a new
language version. Its supported core consists of scalar values, flat records
and entities, relations of flat rows, and `Option<Row>` results. Expressions
cover variables, fields, scalar comparisons, Boolean short circuiting, checked
arithmetic, conditionals, local bindings, and acyclic first-order calls whose
bodies stay within this core. Receiver calls lower to explicit first arguments.

Queries cover selection, projection to a flat heading, explicit equijoin,
same-heading union, `count`, checked `sum`, and `choose_min` with a declared
scalar key tuple. A key for `choose_min` must distinguish **all** distinct rows,
not merely resolve the minimum tie. The C5 boundary covers public Board/Offer
values, the selected offer subset, budget, and one terminal request.

Arbitrary nested records/relations/options, general result packaging, the
complete source grammar and JSON implementation, every Rust allocation/fuel
charge, and all machine-code behavior remain outside the proof. For example,
the combined `Stats` record containing an optional row is outside this core;
its three aggregate results are checked separately. Existing S2 programs keep
their behavior. A formal-coverage adapter must report an unsupported construct
explicitly instead of labeling the whole program proved.

## Intended statements

The following are proposed theorem statements, not existing results or final
Lean declaration names. The report must publish the actual statements and
their dependencies, including any gap from this proposal.

| Target | Statement and necessary hypotheses |
|---|---|
| Core type preservation | If the executable core type checker accepts the acyclic function table and entry `e : T`, the environment matches its context, and evaluation succeeds with `v`, then `v` has type `T`. Prove checker soundness against a separately stated typing relation; do not add the desired result as an admission. |
| Query meaning | For typed finite input sets and successful evaluation, selection is predicate restriction, projection is the image set with duplicates removed, union is set union, and equijoin contains exactly the compatible input pairs projected to the output heading. These operations preserve the stated output heading. |
| Aggregates | Empty count/sum are zero and empty minimum is `None`. Successful sum equals the mathematical sum and is in the Nat64 range. Given a distinguishing key, a returned minimum belongs to the input and has a least key. Conflicting keys or arithmetic failure never become successful values. |
| Receiver lowering | For covered, well-typed bodies, receiver invocation and explicit-first-argument invocation produce the same value under the core's declared evaluation semantics. Compare at equal core evaluator fuel; do not claim equal source digests, receipt bytes, compilation charges, or total Rust fuel. |
| Effect separation | Evaluation of an accepted pure core expression has an empty observation trace and spends no observation price. Public preparation of a terminal request has the same property. A stopped/refused preparation cannot become a checked C5 result. |
| C5 and evidence boundary | Successful public-value lowering preserves board ID/version, outer bits, edit mask, budget, and exactly the passed offer set/prices. The boundary checker accepts only matching request/context fields and readings present in the supplied issued ledger. It delegates the finite repair predicate to the existing S1 specification/checker. |

Use a small, executable Lean core and a separate declarative set/typing
specification. A predicate named `Checked` must not simply assume the
conclusion the theorem is meant to establish. The C5 result remains conditional
on the admitted observation authority and the existing finite specification.
Do not reclassify an ordinary `Evaluated` value as a mathematical certificate.

The public adapter theorem concerns typed values and an S1 request model.
Rust text generation and parsing of the generated S1 source are checked by
finite comparison; a general parser/renderer proof is a remaining bridge.
Similarly, a coverage adapter from the Rust AST to this core is tested rather
than asserted correct for all programs.

## Checks and deliverables

1. Add Lean core/proof modules, provisionally `AutoPFiniteCore`, and a scoped
   executable census. Publish each theorem's axiom census and source/import
   hashes. No `sorry`, new axiom, or `Classical.choice`; any use of `propext`
   or `Quot.sound` is reported per declaration. Add mutation cases that make
   actual semantic claims false, not merely break names or syntax.
2. Execute the Lean reference independently of the Rust interpreter. Compare
   canonical values from the existing 16-relation / 256-pair universe and 32
   receiver inputs, including projection collisions, empty inputs, reordered
   rows/fields, conflicting keys, and non-distinguishing minimum keys. The
   corpus must exercise source parsing, normalization, core extraction, Lean
   execution, and Rust execution; hard-coded expected hashes are insufficient.
3. Add boundary cases for `Nat64` maximum, overflow/underflow, short-circuit
   evaluation, incorrect types, exhausted fuel, and unsupported formal
   constructs. Compare successful values and the specified error categories;
   record implementation-specific fuel stops separately.
4. Retain the existing independent C5 checks: 1,024 carrier/mask cases,
   50,176 lowered executions, and 120 outside-domain residuals. Add a focused
   offer-subset corpus on the both-feasible public board with ID/version 1,
   `outer = 0b0001`, `editable = 0b11111`, and budget 8: all 16
   subsets of the four instruments, 64 informative price triples from
   `{0,1,2,3}^3`, and both hidden values (2,048 cases); hold the uninformative
   instrument price at zero. The fixed budget admits every available
   informative read plus its minimum permitted edit in this corpus. Empty and
   uninformative-only offers must yield the specified residual. This is not
   an exhaustive test of arbitrary prices or budgets.
5. Mutate the join field, filter, projection deduplication, receiver argument,
   offer subset, version, request, source/input binding, reading, and certificate.
   Require detection by the relevant semantic comparison or checker, including
   resealed digests. Exercise saved receipts through the public parser and CLI.
   A pure failure must issue no observation. Report false accepts and valid
   cases rejected, rather than only the number of mutations attempted.
6. Run the offline Rust workspace build/tests, the required S1/S2 gates, pinned
   `lake build`, the new scoped Lean execution/proof gate, and the existing C5
   receipt checks. Save fresh results, theorem statements, axiom dependencies,
   corpus sizes, elapsed time, evidence bytes, failures, and ignored tests.
   Preserve all earlier evidence. Gate configuration must actually execute the
   new Lean comparison, even from an empty scoped build cache.

The deliverable is a coverage table linking each supported construct to its
Lean statement, independent executable comparison, and remaining implementation
bridge, together with one reproducible command path. S3 succeeds when those
bounded claims pass; it does not establish full compiler verification, a
performance advantage, novel hardware, or physical witnessing.

## Effort and unresolved decisions

The 52-hour ceiling allocates 8 hours to the core and coverage boundary, 16 to
typing/query/aggregate proofs, 8 to receiver/effect/C5 boundary statements,
14 to independent comparison, mutations, integration and reporting, and 6 to
user review. Agents do implementation and checking; user effort is primarily
decisions and review. Stop and report a narrower result if the allowance is
consumed, rather than silently extending it or marking missing proofs complete.

The substantive decision is whether to approve this selected flat core or
require the full nested S2 language in S3. I recommend the selected core under
the existing allowance. Complete parser correctness, arbitrary nested values,
exact Rust cost preservation, and physical authority are explicit open bridges.
There is no assumed mathematical novelty or measured speed gain from this work;
its practical value is a checked semantic boundary for later agent and device
experiments.

[AGENTS.md](../../../../AGENTS.md) requires: “Before implementing a new reconstruction
slice, present its source, assumptions, intended result, checks, and unresolved
questions. Wait for the user's agreement on that slice.” This proposal supplies
those items. Approval to review and merge S2 does not authorize implementing S3.
