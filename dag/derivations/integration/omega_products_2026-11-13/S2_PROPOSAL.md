# S2 proposal: a finite language for objects, functions, and relations

Implementation follow-up: the user agreed to this slice and authorized its
implementation, checks, commit, push, and PR. See [the S2 result](s2/REPORT.md).
The original pre-implementation status and proposal below are preserved.

Status: **proposed for agreement; no S2 implementation has begun**. Prepared
after PR #95 merged at `791ac3c6756d78eb28e5e895e7f55f4d5ce1218f`. This is the
ordinary-language slice in [EXPERIMENTS.md](EXPERIMENTS.md), with a 44-hour
engineering allowance including roughly 5 hours of user review. It is a scope
ceiling, not a measured delivery forecast.

**Source and dependency boundary**

- Start from the merged [S1 contract and implementation](../../../../code/rust/autop_s1/README.md)
  at the revision above, and the existing [language design](LANGUAGE.md).
- Use Anomalon `a3303b18e23ca76ee95bdb864c8292b19657eda5` as a read-only reference:
  `omega_engine/crates_rs/auto_p/src/compiler/{lexer,parser,sql_normal_form}.rs`
  and `omega_simplex_autop/grammar/atp_grammar_05_status_and_roadmap.ebnf`.
  The inspected SQL-profile and grammar hashes still match the original
  [source pins](source_pins.tsv). Do not import or build the legacy project.
- Existing DER-342/338/339 continue to justify the finite C5 specification.
  The active [Atlas](../../../../atlas/atlas.md) and DAG retain the distinction
  between supplied models, formal statements, and performed witnessing.
  These do not already establish general source-language semantics.
- Keep `omega.c5.v1` and its receipts compatible. Introduce the executable
  `omega.finite.v1` profile explicitly. The descriptive legacy grammar's ban
  on evaluation and query keywords is not silently reinterpreted.

**Assumptions to agree**

1. Ordinary typed evaluation and finite relational algebra are supplied
   engineering semantics. They are not claimed as deductions from `<>`.
2. Values are immutable and exact: `Bool`, checked `Nat64`, small finite enums,
   structural records, typed entity IDs, and `Option<T>`. No floating-point
   values or implicit numeric coercions are admitted in this profile.
3. An entity is an immutable snapshot with a typed identity, version, and state.
   Identity comparison concerns the typed ID; snapshot comparison includes
   version and state. A method is a pure function with an explicit receiver.
4. A relation is a finite set of records with a declared heading. Identical
   rows coalesce; conflicting rows under a declared key are rejected. Projection
   removes duplicates. This profile has no NULL, SQL bag semantics, or implicit
   ordering. Union requires matching headings and types; join keys are explicit.
5. The observation authority remains trusted, deterministic, and immutable.
   A host-issued observation capability is bound to one board and version;
   source programs cannot construct it from ordinary records or integers.
6. Pure evaluation consumes a separate fuel allowance. Its work counts do not
   become observation prices, elapsed time, or a proof of cost optimality.

**Intended result**

A Rust interpreter accepts one coherent source language with record/entity
declarations, named nonrecursive pure functions, pure receiver methods, and
finite relation queries. Selection, projection, explicit inner join, union,
`count`, checked `sum`, and deterministic `choose_min` operate on the same
typed values used by functions and methods. `count(empty)=0`, `sum(empty)=0`,
and `choose_min(empty)=None`; ties require a full stable key.

A named entry action may invoke the existing C5 resolve operation once per
invocation through an explicit `observe`/`spend` capability. Pure functions,
methods, and query predicates cannot perform that action. At this boundary,
public values and offered instruments lower deterministically to the S1
profile, which retains its independent repair checker.

Illustrative syntax to settle during agreement, not accepted code today:

```text
profile omega.finite.v1

record Offer { board: BoardId, instrument: Instrument, price: Nat64 }
entity Board { id: BoardId, version: Nat64, outer: Bits4, editable: EdgeMask }

fn Board.accepts(o: Offer) -> Bool = self.id == o.board

fn offers_for(b: Board, offers: Relation<Offer>) -> Relation<Offer> =
    from o in offers
    where b.accepts(o)
    select o

action resolve(b: Board, offers: Relation<Offer>, cap: ObserveCap, budget: Nat64)
    -> C5Outcome effects { observe(cap), spend(budget) } =
    c5.resolve(b, offers_for(b, offers), cap, budget)
```

The demonstration supplies the S1 public board and the four priced offers.
It must reproduce the two different repairs, exclude the uninformative free
read, and preserve the distinction between read price spent and edit price
reserved. Additional pure examples demonstrate join, projection, union, and
aggregation, rather than merely spelling the old case in a new syntax.

Ordinary evaluation returns a typed value and work record. Only the existing
independent C5 checker can issue a `Checked` C5 plan. A source-defined value,
type label, or digest cannot manufacture that evidence. The result binds the
original S2 source, generated S1 source, entity version, input relation,
request, and contract revision. Rechecking must recompute the declared
lowering; copying an S2 source digest beside an unrelated S1 receipt is rejected.

Any optimum remains relative to the offers actually passed to C5. A query can
remove a useful offer and cause a higher price or an unresolved result; the
interpreter must not describe that as an optimum over the original catalogue.

Proposed limits: 64 KiB source, 128 declarations, 16 record fields, nesting
depth 16, 4,096 rows per materialized relation, 16,384 total live rows,
100,000 live value nodes, 1 MiB serialized output, and 1,000,000 evaluator
steps. Define step charging for expression visits, scalar comparisons,
value-node construction, and candidate join pairs before implementation.
Limits apply during parsing, lowering, evaluation, and serialization, including
copied nested values. Enforce limits while constructing intermediates;
checking the limit only after allocating a large join is not acceptable.
Overflow and fuel exhaustion return explicit stops.

This slice excludes mutable state commits, inheritance, first-class closures,
general recursion, recursive queries, distributed transactions, persistent
databases, arbitrary external I/O, and hardware backends. Pure named functions
and immutable entity methods provide the first functional/OOP combination.
Later features require a separate agreed boundary. General Lean preservation
proofs remain S3 work, not an implied S2 result.

**Checks that decide whether S2 is done**

| Check | Required observation |
|---|---|
| Parsing and typing | Valid examples execute; unknown names, duplicate definitions, wrong fields/keys, incompatible headings, bad argument types, cyclic calls, and unsupported profiles fail before observation |
| Method lowering | Receiver syntax and its explicit-function equivalent agree on declared finite inputs; field declaration order does not change the value |
| Relational semantics | An independent direct-set oracle agrees on all 16 relations over a four-row binary universe and all 256 relation pairs for selection/projection/union/join tests |
| Query boundaries | Empty inputs, duplicate projection rows, key conflicts, permutations, join multiplicity, empty aggregates, ties, overflow, and refusal of NULL/bag syntax have specified outcomes |
| Effect separation | Pure functions/methods/predicates cannot observe or spend; forged, wrong-board, or stale-version capabilities are rejected; pure-query failure issues no read |
| S1 integration | The existing 1,024-case and 50,176-execution corpora still pass; an S2 corpus reproduces their plans, selections, prices, and typed residuals after deterministic lowering |
| Source/evidence binding | Changed S2 source, query inputs, generated S1 source, board/version, request ID, readings, or certificates fail rechecking, including mutations with recomputed digests |
| Resource limits | A join, deep expression, and large relation stop before exceeding the declared bounds; no read or edit charge is invented after a stop |
| Repository compatibility | Offline workspace build/tests, pinned `lake build`, and the required S1 gate pass; existing historical evidence remains unchanged |

Report actual counts, failures, ignored tests, elapsed time, and evidence bytes.
Compare query results against an independent oracle; do not use a second call
to the same interpreter as the oracle. These checks give bounded executable
evidence, not a general compiler-preservation theorem or a performance win.

**Effort and unresolved decisions**

The proposed 44-hour allowance is 10 hours for grammar/types, 12 for pure and
relational evaluation, 10 for the S1 effect adapter, and 12 for checking,
integration, documentation, and review. Human review is included, not added
above that limit. Revisit the scope if the allowance is consumed without the
stated result; do not silently expand into the next slice.

The decisions for agreement are the bounded first-order feature set, immutable
entities, one C5 action per invocation, and the stated size/fuel limits. Syntax
spelling can be refined within those semantics. A measured performance target
is deferred until there is a correct interpreter and an ordinary baseline.

[AGENTS.md](../../../../AGENTS.md) requires: “Before implementing a new reconstruction
slice, present its source, assumptions, intended result, checks, and unresolved
questions. Wait for the user's agreement on that slice.” This document supplies
that proposal. Agreement to merge S1 does not authorize implementing S2.
