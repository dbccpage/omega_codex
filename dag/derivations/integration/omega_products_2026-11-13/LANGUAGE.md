# AutoP/Ω: one executable language

Proposed versioned profile; no parser or runtime changes have been made. Sources and exact revisions are in [PROVENANCE.md](PROVENANCE.md).

**The unification**

Use one typed core in which objects are named entities with immutable state versions, functions transform values, and relations are finite collections of typed records. Methods elaborate to functions; relation queries elaborate to relational operators; state changes elaborate to explicit transactions. They share values, types, effects, and error handling.

| Surface idea | Core meaning | Important rule |
|---|---|---|
| Object | `Entity<Id, State>` | Stable ID is distinct from the current state and from observational equivalence |
| Method | Function with a receiver | A pure method reads a snapshot; an updating method consumes a write capability |
| Function | Typed value transformation | Pure evaluation is deterministic; external interaction appears in the effect type |
| Relation | Finite set of records with a declared heading | Initial profile uses set semantics, explicit keys, and no SQL NULL |
| Query | Selection, projection, join, union, and aggregation | Projection removes duplicates; aggregation declares its algebra and empty-case behaviour |
| Update | Versioned change with before/after boundary | Commit checks the expected version and permitted changes |
| Observation | Capability-mediated reading of a supplied instrument | Records which question was read, price, state version, and observation provenance |
| Proof/certificate | Evidence checked against a specific judgement | A flag, proof string, or digest cannot certify its own mathematical content |

This preserves useful OOP encapsulation and identity without making inheritance or mutable aliasing foundational. Traits/interfaces provide named capabilities; structural records provide data. First-class functions and algebraic data types provide the functional side. Relations eliminate the need for a separate ORM to describe the same records twice.

The first profile should use finite exact types: `Bool`, bounded integers with checked overflow, records, variants, finite lists/sets, entity IDs, and exact rationals only where required. General recursion can be added as a budgeted effect returning `Stopped`; it must not silently enter a total proof fragment. Relational recursion and negation require separate semantics; start with nonrecursive queries. SQL bags, NULL/three-valued logic, collation, transactions spanning external databases, and floating-point arithmetic are later profiles with explicit compatibility tests.

**The legacy design choice that must be explicit**

The old EBNF status file quarantines `repair` and forbids words including `select`, `match`, `update`, `run`, and `await`, to keep AutoP descriptive. The actual Rust parser has advanced beyond parts of that status table. Its existence does not make the prohibition compatible with a general-purpose executable language.

Proposed decision: keep the descriptive contract fragment and add an explicitly effectful executable profile under one language. A module declares its profile/version; old files retain their meaning. `contract` says what must hold; `fn` computes a pure value; `action` declares observation or state effects. A proof term cannot execute an action. This is a proposal to revise the language boundary, not a silent reinterpretation of old grammar.

The Rust legacy compiler is useful reference material: lexer/parser structure, typed declarations, PTIR, bytecode versioning, receipt binding, multi-module handling, and the narrow SQL profile. Its `sql_normal_form.rs` explicitly does not accept proof bodies/flags as evidence. Preserve that rule. The stubbed Lean bridge always returns `LakeNotFound`; it is not an available proof service. Topological opcode names in PTIR are not evidence of a quantum processor or a complete high-level programming semantics.

**A proposed program**

The following is design syntax, not a program accepted by the current compiler. `BoardView` intentionally contains the public outer bits and permitted edges, while the hidden chord remains with the instrument service.

```text
profile omega.finite.v1

entity BoardView {
    id: BoardId
    version: Version
    outer: Bits<4>
    editable: Set<Edge>
}

relation Offers {
    board: BoardId
    instrument: InstrumentId
    question: QuestionId
    price: Nat
}

fn BoardView.allowed(e: Edge) -> Bool = contains(self.editable, e)

fn cheapest_left_face(id: BoardId, offers: Relation<Offers>)
    -> Option<Offer> =
    from o in offers
    where o.board == id && o.question == LeftFace
    choose_min (o.price, o.instrument)

action resolve(view: BoardView, cap: ObserveCap, budget: Budget)
    -> Outcome<RepairPlan>
    effects { observe(cap), spend(budget) }
{
    let offer = require_some(cheapest_left_face(view.id, Offers))
    let reading = observe(cap, offer.instrument, view.version)
    let proposal = propose_minimum_edit(view, reading)
    return check_repair(view, reading, proposal)
}
```

`choose_min` is deterministic because its key includes a tie-breaker. Its evaluation cost is charged; it does not invoke a free optimisation oracle. In this example the left-face read is chosen because the particular prices are `(3,1,2)`. A general policy planner must compare instruments by both sufficiency and price, not assume the cheapest available instrument is informative.

`check_repair` binds the reading and candidate to the source version, permitted-edge mask, and exact question. For a hidden state, the trusted instrument adapter or a separately checked model must provide enough evidence to establish that the reading corresponds to that state. A fabricated `reading.value` is not admissible just because its type says `Reading`.

The first implementation need not accept every feature illustrated here. Its initial grammar can support a named finite case, relations of read offers, a single query, an observation request, and a checked repair result. Methods and queries must lower to that same semantic kernel. The example defines the destination; slice S1 in [EXPERIMENTS.md](EXPERIMENTS.md) defines the first implementation boundary.

**Core judgement and runtime outcomes**

Use the proposed judgement `Γ ⊢A e : T ! ε`, where `A` records admissions and `ε` records effects. Examples of effects are `Read<question>`, `Write<entity>`, `Spend<unit>`, and `Device<contract>`. They are not interchangeable. Method invocation cannot erase an observation price or obtain a write permission through a pure function.

An evaluation returns one of:

```text
Checked(value, evidence, work, receipt)
Unresolved(typed_obligation, checked_partial_evidence, work, receipt)
Refused(reason, work, receipt)
Stopped(budget_or_transport_reason, work, receipt)
```

`Checked` is always relative to a named proposition and checker. It does not mean the external source is truthful or the whole program is correct. A hardware timeout is `Stopped`, not `false`; a wrong certificate is a rejection, not a proof that the task has no solution. This follows the useful distinction already present in `omega_atpu` among `AnswerCertified`, `ResidualChecked`, and `NoAcceptedEvidence`.

An execution record needs the contract revision, actual inputs or their resolvable digests, state version, admissions, checker identity, evidence, and observed costs. Recorded mathematical proof, finite replay, physical observation, and model prediction get distinct tags. DER-341's role adapter gate checks declaration membership only; it does not prove the validity of an adapter's hypothesis. The new language must not elevate that membership check into semantic certification.

**Lowering and backend contract**

```text
AutoP/Ω source
  -> typed core + effects + explicit obligations
  -> finite relational / cochain operations
  -> Rust interpreter or a declared physical kernel
  -> independent checker
  -> typed result and bound execution record
```

A useful initial operation family is `Project`, `Join`, `ApplyFiniteMap`, `Observe`, `XorBoundary`, `CheckGauge`, `CheckSeparator`, and `CheckRankModP`. These are proposed core operations, not claims that the old PTIR already implements them. Only `XorBoundary`/`CheckGauge` for the fixed C5 board go to the breadboard. `CheckRankModP` can later use the existing FPGA design. General SQL joins and arbitrary object methods do not run on that breadboard.

Keep the trusted evaluator/checker small. An LLM, optimiser, CPU, FPGA, or analog proposer may suggest candidates. Checking may still be expensive; count it. Runtime shape checks, input-size limits, integer overflow checks, and deterministic encodings are necessary for any theorem about an abstract finite checker to apply to its implementation.

Compiler targets, proposed rather than proved here:

| Target | Required statement | Necessary countertests |
|---|---|---|
| Pure lowering | Evaluating source and core returns the same value | Reordered fields, empty relation, duplicate projection, numeric overflow |
| Query lowering | Same finite set under the declared profile | NULL/bag input refused, join-key mismatch, schema/version mismatch |
| Checked device call | An accepted response establishes the request's finite predicate | Wrong request tag, stale input, mutated certificate, truncation, timeout |
| State update | Commit obeys the edit mask and version rule | Replay, forbidden flip, concurrent stale writer |
| Observation | A result is supported by admitted reads, with every read charged | Hidden-state leakage, free extra read, forged reading |

Semantic preservation does not automatically preserve costs. Work counts can compose additively for stated operations; parallel elapsed time generally does not. Record measured end-to-end time separately. If future optimisation quotients states, require continuation-stable equivalence, as in DER-39, rather than matching current outputs alone.

Rust and Lean remain the repository's implementation languages. This language's syntax can initially live in Markdown examples and Rust test fixtures. Firmware should be Rust; the already existing Verilog remains in its legacy owner until a separately agreed hardware ownership decision. No wholesale compiler, HDL, or historical-source import is proposed.
