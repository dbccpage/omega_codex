---
doc: 022_finite_presentation_calculus_for_computation.md
status: research_draft
authority_effect: None
document_class: CHAPTER_STEM_PAPER
paper_id: "PO-022"
series: "004_projection_obstruction / 022_finite_presentation_calculus_for_computation"
series_position: "PO-022"
date: "2026-08-13"
version: "v0.1.0"
---

# Paper 022 (PO-022): A Finite Presentation Calculus for Computation

**Series:** `004_projection_obstruction` / `PO-022`
**Author:** Jeremy H. Carroll
**Date:** 2026-08-13
**Version:** v0.1.0
**AuthorityEffect:** `None`

> **Scope fence.** This draft proposes a finite, receipt-bearing operational
> calculus in which computation transforms presentations. It does not refute
> Turing's theorem, decide the halting problem, prove that physical reality is
> discrete, or establish that every physical process is computational. The
> formal definitions and theorem queue below are the objects to be checked.

---

## Abstract

The Turing machine is a precise and extraordinarily successful presentation of
effective symbolic computation. It is not thereby a primitive ontology of
computation. Its tape, ordered addresses, distinguished head, fixed transition
table, globally ordered steps, unbounded blank supply, and binary halting
question are declared structure.

We propose a **Finite Presentation Calculus** (FPC) in which every available
configuration is a finite presentation, every transition is typed and
receipt-bearing, and refusal, quiescence, awaiting observation, exhaustion,
completion, structural extension, and absorption remain distinct. Productive
unbounded behavior is represented by a prefix-compatible family of finite
traces rather than by assuming a completed infinite execution object.

The aim is not to weaken computability theory by vocabulary. It is to expose
the imports required to recover tape computation and to determine which
classical results transport to a resource-accounted, presentation-relative
machine. FPC is designed to connect primitive projection obstruction, DDA
receipts, AutoP, and a small silicon reference machine.

## 1. Research question

The paper asks:

> What is the weakest finite presented structure sufficient to call a
> witnessed transformation a computation, and which additional imports are
> required to recover a Turing machine?

This is deliberately weaker than asking what computation "really is." The
paper compares presentations by the operational questions they preserve.

## 2. Core finite presentation machine

### 2.1 Presented stages

A **presented stage** is a finite, canonical artifact

\[
s=(X_s,\Sigma_s,D_s,P_s),
\]

where:

- \(X_s\) is a finite carrier of currently admitted items;
- \(\Sigma_s\) is a finite signature of admitted constructors and relations;
- \(D_s\) is finite state data over that signature; and
- \(P_s\) is a finite ledger of protected distinctions and invariants.

Finiteness is stage-relative. The calculus may admit a rule producing a larger
finite stage without postulating a completed carrier containing every future
stage.

### 2.2 Machine data

A versioned **Finite Presentation Machine** is declared data

\[
\mathfrak M=(S,E,\operatorname{step},\operatorname{enabled},K,T),
\]

where:

- \(S\) is a represented family of finite stages;
- \(E\) is a finite event grammar for the machine version;
- \(\operatorname{step}:S\times E\to\operatorname{StepResult}(S)\) is total;
- \(\operatorname{enabled}:S\to\mathcal P(E)\) is computed by declared guards;
- \(K\) is a cost and resource ledger; and
- \(T\) is a terminal policy, separate from the transition function.

The proposed result type is:

```text
Advanced(next_stage, receipt)
Refused(reason, receipt)
Awaiting(requirement, receipt)
Exhausted(resource, receipt)
Completed(value, receipt)
Absorbed(terminal, receipt)
```

The constructors are not interchangeable labels. A receipt binds the machine,
policy, prior stage, event, next artifact or refusal, resource change, and
parent receipts. It has `AuthorityEffect: None`.

### 2.3 Traces

A finite trace is a composable list of admitted step receipts. Replay checks
every boundary:

\[
\operatorname{post}(r_i)=\operatorname{pre}(r_{i+1}).
\]

A trace hash proves byte integrity only. Semantic replay requires re-executing
the declared transition checker against the bound inputs and implementation.

### 2.4 Quiescence, absorption, and productivity

These conditions must not be collapsed:

- **Quiescent:** no event in the current grammar is enabled, but the stage is
  not marked absorbing and may receive a context extension.
- **Absorbed:** the declared terminal policy marks the stage terminal and every
  admitted continuation preserves that terminal status.
- **Awaiting:** a named requirement is absent; this is neither success nor
  impossibility.
- **Exhausted:** a declared finite budget has been consumed.
- **Productive:** there is a prefix-compatible family \((t_n)_{n\in\mathbb N}\)
  of legal finite traces with \(t_n\) a prefix of \(t_{n+1}\) and
  \(|t_n|\ge n\).

Pointwise existence of some trace of each length is insufficient for
productivity because the witnesses need not form one compatible run.

## 3. Computation is target-relative

For a question family \(F:S\to Z\), a presentation map \(p:S\to Y\) is
adequate exactly when \(F\) is constant on every fiber of \(p\). To avoid the
surjectivity gap in a factorization claim, we set the reduced codomain to
\(\operatorname{im}(p)\), or explicitly assume that \(p\) is surjective.

The primitive obstruction is

\[
\mathcal O_{p,F}
=\{(s,s')\mid p(s)=p(s')\ \land\ F(s)\ne F(s')\}.
\]

The calculus therefore does not ask whether one machine presentation is
absolutely complete. It asks whether it preserves a declared family of
questions about executions, costs, residuals, and terminals.

## 4. Where binary first appears

Primitive difference does not force a cosmic binary alphabet. The finite
derivation has four steps:

1. two stages or occurrences are admitted;
2. a declared observer separates them;
3. the observer therefore has at least two equivalence classes; and
4. two distinct marks suffice to encode exactly two classes.

Calling those marks \(0\) and \(1\) is a code choice. One bit is the minimum
fixed-length label for exactly two observed classes. Shannon information
requires additional imports: a source, probability law, repeated uses, and a
coding objective.

## 5. Recovering the Turing presentation

The classical machine in Turing's 1936 paper is the primary comparison, not a
straw man. A recovery theorem must explicitly supply:

1. a linearly ordered address carrier;
2. a finite tape alphabet with a blank symbol;
3. a distinguished head location;
4. read, write, and shift operations;
5. an inductive or externally supplied fresh-address rule;
6. a fixed transition table;
7. a scheduler defining the next global step; and
8. a terminal observation corresponding to the selected halting states.

The first formal target is a **bounded simulation theorem**: for a Turing
machine \(M\), input \(w\), and finite horizon \(n\), construct an FPC stage
whose first \(n\) replayed transitions agree with \(M(w)\). This theorem would
show expressiveness within a bound. It would not yet supply one internal object
containing every horizon.

The second target asks whether a compatible family of these simulations gives
a universal simulation presentation. If it does, the corresponding diagonal
obstruction is expected to transport. If it does not, the failed premise must
be named rather than advertised as a decision procedure.

Turing's original result remains the baseline: [A. M. Turing, _On Computable
Numbers, with an Application to the Entscheidungsproblem_
(1936–37)](https://doi.org/10.1112/plms/s2-42.1.230).

## 6. Relation to neighboring work

FPC overlaps established operational semantics, transition systems, Petri-net
style concurrency, abstract interpretation, proof-carrying execution, and
counterexample-guided refinement. In particular, abstraction refinement
already repairs abstractions exposed by spurious counterexamples. [Clarke,
Grumberg, Jha, Lu, and Veith
(2000)](https://web.stanford.edu/class/cs357/cegar.pdf)

The proposed delta is not "machines have states and transitions." It is the
integration of:

- target-relative projection adequacy;
- typed terminal distinctions;
- same-presentation repair versus licensed structure extension;
- costed, replayable receipts;
- an explicit no-self-authorization boundary; and
- a compiler target whose execution evidence remains separate from authority.

Whether that integration is novel remains a literature and benchmark
obligation.

## 7. DDA and AutoP contact

DDA letters classify what a transition did to an obstruction; FPC terminal
classes classify the execution's current disposition. These are orthogonal
axes. For example, a DDA `M` step records typed refusal, while the machine may
remain live and accept another event.

The existing AutoP estate is a candidate surface:

- `autop_specification_language/grammar/` contains ANTLR and EBNF grammars;
- `autop_compiler_versionsioned/` contains Rust compiler experiments; and
- the older `omega_core/src/compiler/` archive contains lexer, parser,
  boundary, lifetime, resource, and emitter sketches.

No current AutoP file is treated as an implementation of FPC. Some grammars
reserve or ban operational words such as `halt`, `compute`, `repair`, and
`schedule`; that is evidence that a separate typed operational module or a
versioned grammar extension is required. An adapter must prove parse/print
round-trip, type preservation, transition preservation, and receipt binding.

## 8. Minimal silicon experiment

The first physical demonstration requires no claim of computational advantage.
A microcontroller or FPGA implementation needs:

- a small finite stage register;
- an event input register;
- a guard table;
- a transition function;
- a budget counter;
- a disposition output; and
- an append-only receipt stream.

The decisive fixture places two executions behind the same conventional stop
bit while exposing distinct FPC dispositions and receipts. The hardware shows
a concrete projection collision; it does not prove that nature implements
FPC.

## 9. Formal theorem queue

| ID | Target | Current status |
| --- | --- | --- |
| FPC-1 | Well-typed step results are exclusive and total | OPEN |
| FPC-2 | Replay of a valid receipt chain reconstructs its endpoint | OPEN |
| FPC-3 | Quiescent and absorbed states are distinct by countermodel | OPEN |
| FPC-4 | Prefix compatibility implies productive finite horizons | OPEN |
| FPC-5 | Exactly two observed classes admit a two-mark code | OPEN |
| FPC-6 | Bounded Turing simulation preserves the first \(n\) steps | OPEN |
| FPC-7 | State the exact premises under which diagonal obstruction transports | OPEN |
| FPC-8 | AutoP adapter preserves typing, steps, and receipts | OPEN |
| FPC-9 | Silicon trace byte-matches the reference interpreter | OPEN |

## 10. Nonclaims and falsifiers

This draft does **not** claim:

- that the halting theorem is false;
- that Turing presented a physical ontology;
- that FPC computes a non-computable function;
- that binary is absent from computation;
- that finite stages eliminate every infinitary quantifier;
- that DDA is already a complete algebra of computation;
- that AutoP currently implements these semantics; or
- that hardware realization establishes physical fundamentality.

The programme fails in its stronger form if FPC adds no operationally relevant
distinction after equal-cost comparison, if its receipts cannot be replayed
independently, or if every claimed departure from the Turing presentation is
merely a renamed standard construction with no new theorem or engineering
benefit.

## 11. Next implementation slice

1. Define the finite enums and receipt schema in a zero-dependency reference
   kernel.
2. Construct the quiescent/absorbed and completed/refused countermodels.
3. Mechanize FPC-1 through FPC-5 in Lean.
4. Implement the bounded Turing adapter and property-test it exhaustively for
   small machines and horizons.
5. Compile the same transition table to a microcontroller or FPGA target.
6. Do not publish a novelty claim until the prior-art and equal-budget
   comparison ledger is complete.
