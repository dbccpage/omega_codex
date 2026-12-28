# AutoP S2: `omega.finite.v1`

This executable profile combines immutable entity methods, first-order pure
functions, and finite set queries in one language. An explicit action lowers
public values to the existing S1 hidden-chord operation. It implements the
[agreed S2 proposal](../../../dag/derivations/integration/omega_products_2026-11-13/S2_PROPOSAL.md).
Ordinary evaluation is supplied engineering semantics; it is not derived from
Genesis or certified by a general Lean compiler theorem. S3 remains deferred.

Run from the repository root:

```powershell
cargo run --offline --manifest-path code/rust/Cargo.toml -p omega_autop_s2 --bin autop-s2 -- eval code/rust/src/autop/autop_s2/examples/relations.autop stats code/rust/src/autop/autop_s2/examples/relations.json
cargo run --offline --manifest-path code/rust/Cargo.toml -p omega_autop_s2 --bin autop-s2 -- run code/rust/src/autop/autop_s2/examples/resolve.autop resolve code/rust/src/autop/autop_s2/examples/board.json --fixture code/rust/src/autop/autop_s2/examples/fixture-zero.json --request 1
cargo run --offline --manifest-path code/rust/Cargo.toml -p omega_autop_s2 --bin autop-s2 -- run code/rust/src/autop/autop_s2/examples/resolve.autop resolve code/rust/src/autop/autop_s2/examples/board.json --fixture code/rust/src/autop/autop_s2/examples/fixture-one.json --request 2
cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_autop_s2
```

The query demo returns three distinct rows, sum 2, and the minimum row
`{x:1,y:0}`. The C5 demos read `left_face` for price 1 and produce edit masks
4 and 1 respectively. Both reserve edit price 1; neither applies an edit.
The free outer-parity offer cannot separate the two hidden completions.

## Source language

The examples are complete accepted source, not pseudocode. Source is ASCII;
`#` begins a line comment. Functions, relation declarations, and actions end
with `;`. Identifiers match `[A-Za-z][A-Za-z0-9_]*`, at most 64 bytes per token.
Put whitespace between a closing generic `>` and an assignment `=`
to distinguish them from the comparison operator `>=`.

```text
profile omega.finite.v1
record Offer { board: BoardId, instrument: Instrument, price: Nat64 }
entity Board { id: BoardId, version: Nat64, outer: Bits4, editable: EdgeMask }
relation Offers: Offer key(board, instrument);
fn Board.accepts(o: Offer) -> Bool = self.id == o.board;
fn offers_for(b: Board, offers: Offers) -> Offers =
    from o in offers where b.accepts(o) select o;
action resolve(b: Board, offers: Offers, cap: ObserveCap, budget: Nat64)
    -> C5Outcome effects { observe(cap), spend(budget) } =
    c5.resolve(b, offers_for(b, offers), cap, budget);
```

The CLI invokes a named entry with a JSON object containing exactly its public
parameters. `cap` is omitted and comes exclusively from the host. The library
entry points are `compile`, `invoke`, and `verify`; `Invocation` carries entry,
raw input JSON, request ID, and fuel. `Module` is opaque and compiled once.

| Construct | Meaning |
|---|---|
| `Bool`, `Nat64` | Exact booleans and unsigned 64-bit integers. `+`, `-`, `*` stop on overflow/underflow. No coercions. |
| `enum Color {red,blue}` | Nominal finite type, at most 32 members; use `Color.red`. Ordering follows declaration order. |
| `record R {x:Nat64}` | Structural heading. Field order and record alias do not affect equality. Literals are `R{x:1}` or `{x:1}`. |
| `entity User {id:Id<User>,version:Nat64,...}` | Nominal immutable snapshot. Comparing IDs concerns identity; comparing snapshots includes version/state. No mutation or inheritance. |
| `id<User>(n)` | Typed ordinary identity. It does not grant observation authority. `BoardId` abbreviates `Id<Board>`. |
| `Bits4`, `EdgeMask` | Exact finite scalars, constructed with `bits4(n)` (0..15), `edges(n)` (0..31). `allows(mask,Edge.e03)` tests membership. S1 edge order is retained. |
| `Option<T>` | `some(x)`, `none<T>`, `is_some(x)`, eager `unwrap_or(option,default)`; no NULL. |
| `Relation<R>` | Finite set of records/entities of heading R. `set<R>[R{...},...]` is a literal. Duplicate full rows coalesce. |
| `relation Rs: R key(x,y);` | Relation alias with scalar key constraint. Conflicting distinct rows refuse. Constraints are checked at input/function/result/literal boundaries. |
| `fn f(...) -> T = e;` | Pure named first-order function. All bodies are typechecked, even dead branches. Cycles are rejected. No closures or recursion. |
| `fn R.f(...) -> T = e;` | Pure method with implicit `self:R`. `r.f(a)` lowers to `R.f(r,a)`, which is also callable explicitly. Receiver type must be declared. |
| `let x = e in body` | Immutable local binding. Shadowing is rejected. |
| `if c then a else b` | One selected branch. `&&` and `||` short-circuit; other function arguments evaluate eagerly. |

Equality is structural for ordinary compound values, nominal for enums/IDs and
entity tags. Ordered comparisons use compatible scalars. `Instrument` and
`Edge` are reserved finite enums with S1 ordering. Primitive, built-in, and
declared names cannot be redefined to acquire an effect.

The set operators share these values and function calls:

```text
from r in rows where predicate(r) select {key:r.x}
from l in left join r in right on l.key == r.key
    where predicate(l) select {x:l.x,y:r.y}
union(left,right)
count(rows)
sum r in rows of r.price
choose_min r in rows by (r.price,r.id)
```

Join has an explicit equality between fields of its two aliases; its right
source is uncorrelated. Projection deduplicates. Union requires compatible
headings/types; it does not infer keys. Key constraints on a receiving alias
are validated. Relations have canonical internal/output order for reproducible
receipts, but the language exposes no positional access or implicit SQL order.
No bags, `SELECT ALL`, NULL, recursive SQL, persistence, or external I/O exist.

`count(empty)=0`, `sum(empty)=0`, `choose_min(empty)=None`. `choose_min` compares
the written scalar key tuple lexicographically; **the tuple must distinguish
every distinct row**, including rows outside the minimum. Otherwise it refuses.
This intentionally explicit tie rule avoids depending on incidental set order.
The full row may be returned as an `Option<R>`.

JSON inputs use numbers for Nat64/IDs/bit scalars, strings for enum members,
objects for records/snapshots, arrays for relations, and either `{"some":v}`
or `{"none":true}` for options. Negative/floating values, duplicate JSON keys,
unknown fields, and NULL are rejected. JSON spellings bind exact input bytes;
row/field permutations can have equal values but different input digests.

## Effect and evidence boundary

Only an action body consisting of one terminal `c5.resolve` can observe. Its
capability and budget arguments must be the declared `observe`/`spend`
parameters. Pure functions, methods, query expressions, and source-defined
values cannot call actions, construct capabilities, or issue C5 evidence.
The host `FixtureCapability` binds an independent complete `BoardSnapshot`
(identity, version, outer bits, editable mask); its chord is private. This is
trusted in-process encapsulation, not isolation from hostile native Rust.

Public preparation evaluates the query, validates keys/types, checks fuel,
and generates S1 source. The boundary rejects offers for another board and
conflicting prices for one instrument. Missing instruments remain a typed S1
residual. An offer filter may raise the selected price or remove all separating
instruments. Any optimality claim is relative to the **passed offer subset**,
within S1's finite task and comparison class, never the original catalogue.

The generated S1 source commits to the S2 contract, raw S2 source, raw input,
and entry. S1 additionally binds the board version, request, and its own
contract. S2's `verify` recomputes public evaluation/lowering, compares work and
generated source, and delegates certificate checking to S1's independent
vertex-label enumeration plus the host's issued-reading ledger. Rechecking
does not issue a new read. Recomputed integrity hashes alone confer no authority.

Ordinary results are `Evaluated` and rechecking reports `EvaluationReplayed`;
this replay uses the same evaluator and is not an independent correctness
proof. The tests' direct-set oracle supplies separate bounded evidence. C5
results retain S1's `Checked`, `Unresolved`, `Stopped`, or `Refused` payload
and its independent work/prices. Only `AnswerChecked` means an independently
checked repair; a stopped/refused result is never accepted as a repair.

`--out NEW_FILE` refuses overwriting. `--fuel N` may lower the default limit.
`replay-fixture ... --receipt FILE --fixture FILE` performs a **fresh fixture
execution** and compares its issued ledger with the saved result. It explicitly
does not authenticate a historical physical reading. A stopped preparation
returns a typed `Problem` and accumulated work, without issuing observation.
After C5 starts, S1's receipt retains any actual read spend even if edit budget
is insufficient. No general database or hardware authority is supplied here.

## Resource contract

[contract.json](contract.json) is hashed into receipts. The maxima are 64 KiB
source, 128 declarations, 16 fields/parameters, nesting 16, 4096 rows per
materialized relation, 16,384 cumulative relation-row insertions, 100,000
cumulative value/JSON nodes, 1 MiB input/output, and 1,000,000 steps. Additional
parser bounds are 16,384 tokens and 64 bytes per token. Cumulative bounds are
conservative refinements of the proposed live bounds: released values do not
refund them, and a workload may stop before reaching another individual maximum.

Charge before expression visits, comparison nodes (scalar count also reported),
value creation/depth validation, row insertion, shifted references, environment
copies, candidate join pairs, input scanning, ordinary-value serialization,
and generated S1 bytes. A compilation charge of source bytes + tokens + visited
type/check nodes is capped independently and included in each invocation.
AST depth is checked during construction, including left-associative chains.
Every inferred type, including anonymous records and local bindings, has the
same depth/100,000-expanded-node bound as declared types. Recursive purity
checks consume compilation fuel; type-checking stops retain the work ledger.
JSON size/depth/node bounds are checked before constructing its tree.
An overlong wire array is refused by the bounded JSON reader before it becomes
a typed relation; an oversized materialized query result returns `Stopped`.
Immutable `Rc` references share values rather than copying nested trees.

Pure output reserves 4096 envelope steps/bytes in addition to metered value
bytes; C5 reserves 65,536 terminal serialization steps/bytes **before** any
read. `serialization_bytes_reserved` is that upper reservation, not measured
receipt length or elapsed work. Value/output expansion is metered even when
its inputs share memory. Total step accounting is an operational fuel policy,
not a machine-instruction count, runtime bound, read price, or optimality proof.

## Provenance and checks

This crate is newly reconstructed against S1 merge
`791ac3c6756d78eb28e5e895e7f55f4d5ce1218f`, on implementation base
`4729e960` (subsequent repository evidence relocations). The read-only design
references are Anomalon `a3303b18e23ca76ee95bdb864c8292b19657eda5`:
`omega_engine/crates_rs/auto_p/src/compiler/{lexer,parser,sql_normal_form}.rs`
and `omega_simplex_autop/grammar/atp_grammar_05_status_and_roadmap.ebnf`.
See the [source pins](../../../dag/derivations/integration/omega_products_2026-11-13/source_pins.tsv).
The profile/version boundary, methods, relational operators, and bounded
evaluation are adapted design decisions, not a copy of that compiler or a
reinterpretation of its descriptive grammar's keyword bans.

Tests cover the 16-relation/256-pair independent oracle, method desugaring,
strict parsing/typing, keys/ties/empty sets, exact arithmetic, source/evidence
mutations, capabilities, CLI behavior, and bounded resource stops. The S2 C5
corpus independently enumerates all 1024 assignments/masks and checks 50,176
lowered executions plus 120 outside-domain residuals. The separate required
S1 gate retains its Rust/Lean comparison. `lake build` checks the pinned
existing mathematics; this slice adds **no new Lean theorem or axiom**.
The general S2 typing/preservation/lowering proof is still a later slice.

The subsequent [S3 report](../../../dag/derivations/integration/omega_products_2026-11-13/s3/README.md)
adds a selected flat Lean core, source-bound theorem audit, and independent
execution comparison through `formal::export_entry` / `export_preparation`.
It preserves the S2 contract. Its coverage manifest lists the remaining
parser/compiler bridges; it is not a proof of the full nested S2 language.

The [PR #107 review report](../../../dag/derivations/integration/omega_products_2026-11-13/s2/review/REPORT.md)
records the saved ordinary-receipt decoder repair and compiler resource fixes.
The original S2 evidence remains unchanged at its recorded contract digest;
the review directory contains fresh evidence for the updated contract.
