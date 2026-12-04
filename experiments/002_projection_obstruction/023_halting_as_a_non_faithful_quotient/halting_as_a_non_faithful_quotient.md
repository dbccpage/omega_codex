---
doc: 023_halting_as_a_non_faithful_quotient.md
status: research_draft
authority_effect: None
document_class: CHAPTER_STEM_PAPER
paper_id: "PO-023"
series: "004_projection_obstruction / 023_halting_as_a_non_faithful_quotient"
series_position: "PO-023"
date: "2026-08-13"
version: "v0.1.0"
---

# Paper 023 (PO-023): Halting as a Non-Faithful Quotient

**Subtitle:** Projection Obstruction in Binary Computational Outcomes
**Series:** `004_projection_obstruction` / `PO-023`
**Author:** Jeremy H. Carroll
**Date:** 2026-08-13
**Version:** v0.1.0
**AuthorityEffect:** `None`

> **Scope fence.** "Non-faithful" means inadequate for a declared target
> functional under the set-theoretic projection-descent law. It does not mean
> that a functor has been proved non-faithful. This paper does not decide the
> halting problem or contradict Turing's undecidability theorem.

---

## Abstract

The classical halting predicate answers one question: whether a represented
machine eventually reaches a selected halting state. A modern execution may
also complete with a value, refuse an untyped request, exhaust a resource,
await evidence or authority, enter a live quiescent state, cycle, or continue
productively. Mapping these behaviors to one bit is a projection.

We define the equivalence relation induced by a binary stopping observation
and apply primitive projection obstruction. Completed and refused finite runs
can share the value "stopped" while differing operationally. Productive and
cyclic runs can share "does not stop" while differing operationally. Therefore
the binary observation does not carry any target functional that separates
either pair. More generally, no binary projection is sufficient for a realized
target family with at least three mutually distinguished outcome classes.

This result is elementary. Its purpose is not to weaken the halting theorem,
but to state precisely which information a binary computational terminal
forgets and to make that loss executable in software and silicon.

## 1. Behaviors and observations

Let \(\mathcal B\) be a declared set of machine behaviors. For the first finite
model it contains witnesses of:

```text
Completed(value, finite_trace)
Refused(reason, finite_trace)
Exhausted(resource, finite_trace)
Awaiting(requirement, finite_trace)
Quiescent(state, finite_trace)
Absorbed(tag, finite_trace)
Cyclic(cycle_witness)
Productive(prefix_compatible_family)
```

These constructors require evidence. In particular, a finite prefix does not
certify divergence or productivity.

Define a coarse **stopping observation**

\[
h:\mathcal B\to\mathbf 2
\]

by \(h(b)=1\) when the represented execution has finitely stopped under the
declared policy, and \(h(b)=0\) for the represented non-stopping witnesses.
This is not asserted to be computable for arbitrary behavior descriptions. It
is a mathematical observation over the admitted witness objects.

The induced relation

\[
b\sim_h b' \quad\Longleftrightarrow\quad h(b)=h(b')
\]

has quotient projection \(\pi_h:\mathcal B\to\mathcal B/{\sim_h}\), whose
image contains at most two classes.

## 2. Operational target

Let

\[
F_{\mathrm{op}}:\mathcal B\to\Omega
\]

record the operational disposition required by a caller: completed, refused,
exhausted, awaiting, quiescent, absorbed, cyclic, or productive. The exact
codomain may be narrowed for a particular experiment.

The stopping quotient is adequate for \(F_{\mathrm{op}}\) only if

\[
h(b)=h(b')\Longrightarrow
F_{\mathrm{op}}(b)=F_{\mathrm{op}}(b').
\]

## 3. Projection-obstruction witnesses

### Proposition 3.1 (Stopped-side collision)

Assume \(b_c\) is a completed finite behavior and \(b_r\) is a refused finite
behavior, both classified as stopped. Then

\[
h(b_c)=h(b_r)=1,
\qquad
F_{\mathrm{op}}(b_c)\ne F_{\mathrm{op}}(b_r).
\]

Hence \((b_c,b_r)\in\mathcal O_{h,F_{\mathrm{op}}}\), and
\(F_{\mathrm{op}}\) does not descend through \(h\).

*Proof.* The first equality is the definition of the stopping observation on
these admitted witnesses. The inequality follows from distinct operational
constructors. Fiber constancy therefore fails. \(\square\)

### Proposition 3.2 (Non-stopping-side collision)

Assume \(b_p\) carries a prefix-compatible productive run and \(b_z\) carries
a cycle witness, neither reaching a selected stopping state. Then

\[
h(b_p)=h(b_z)=0,
\qquad
F_{\mathrm{op}}(b_p)\ne F_{\mathrm{op}}(b_z).
\]

Thus the non-stopping fiber also contains an operational obstruction.

### Proposition 3.3 (Binary capacity ceiling)

Let \(F:\mathcal B\to\Omega\) realize at least three values. No map
\(q:\mathcal B\to\mathbf 2\) can be sufficient for \(F\).

*Proof sketch.* Choose three behaviors with pairwise distinct \(F\)-values.
Two have the same \(q\)-value by the finite pigeonhole principle. Those two
form a projection-obstruction witness. \(\square\)

The Lean proof of this proposition is an open publication gate even though the
finite argument is elementary.

## 4. What the result says

The result says that a one-bit terminal observation cannot answer every richer
operational question. It establishes neither that the classical halting
predicate is mistaken nor that its undecidability proof is avoidable.

The distinction is:

```text
classical question:
    does this machine eventually reach a selected halting state?

FPC question:
    what witnessed disposition does this execution occupy, what did it cost,
    which distinctions survive, and what continuation authority exists?
```

The second question contains the first only after an explicit adapter and
terminal policy are supplied.

## 5. Undecidability transport obligation

Turing proved that no machine in the relevant effective class decides the
selected machine-behavior question for all encoded machines and inputs. This
paper does not propose such a decider. [Turing
(1936–37)](https://doi.org/10.1112/plms/s2-42.1.230)

Instead it creates a transport problem. Given an embedding

\[
J:\mathrm{TMConfig}\to\mathrm{FPCStage},
\]

we must ask:

1. Does \(J\) preserve every Turing transition?
2. Does it preserve the selected halting predicate?
3. Is machine encoding internal and effective?
4. Does FPC represent the unbounded carrier or only each finite horizon?
5. Does a proposed FPC evaluator decide the old predicate, or merely return a
   richer typed refusal when evidence is unavailable?

If the universal simulation and self-encoding premises hold, the diagonal
obstruction is expected to reappear. If one fails, the exact failed premise is
the result. A typed refusal is not a halting oracle.

## 6. Why this is projection obstruction

The paper is an application of the primitive descent law, not a new proof of
that law. With reduced codomain set to \(\operatorname{im}(h)\), the quotient
is sufficient for \(F\) if and only if \(F\) is constant on each stopping
fiber. Propositions 3.1 and 3.2 explicitly refute that condition for
\(F_{\mathrm{op}}\).

Repair choices are target-relative:

- refine the one-bit output to an operational sum type;
- retain the full receipt while exposing a one-bit compatibility view;
- add an observer able to separate productive from cyclic behavior; or
- refuse a classification when the required witness is absent.

None is automatically minimal. A candidate family and cost order are required
before "most compressed" has a meaning, and tied co-minima must be retained.

## 7. Software and silicon falsifier

The smallest executable witness uses four programs or traces:

| Fixture | Stop bit | Operational disposition |
| --- | --- | --- |
| Return a value | 1 | Completed |
| Reject an invalid event | 1 | Refused |
| Repeat a witnessed cycle | 0 | Cyclic |
| Extend a compatible trace family | 0 | Productive |

A reference interpreter emits both the stop bit and the typed disposition. A
microcontroller or FPGA emits the same one-bit LED state for each collision
pair while its receipt port emits distinct tags and hashes.

This demonstration falsifies only the claim that the stop bit is sufficient
for the declared operational target. It does not demonstrate super-Turing
computation or a hardware speedup.

## 8. Relationship to AutoP and DDA

PO-022 supplies the proposed machine semantics. AutoP may become its source
language after a versioned adapter is proved. DDA records the obstruction role
of each step, while the operational disposition records the behavior class.

The compiler must never infer `Productive` from an arbitrary long finite trace
or infer `Cyclic` from a repeated digest without state and transition identity.
These are load-bearing negative tests.

## 9. Formal theorem queue

| ID | Target | Current status |
| --- | --- | --- |
| HQ-1 | `sameStop` is an equivalence relation | OPEN |
| HQ-2 | The quotient image has at most two classes | OPEN |
| HQ-3 | Completed/refused is a fiber-collision witness | PAPER PROOF; LEAN OPEN |
| HQ-4 | Productive/cyclic is a fiber-collision witness | PAPER PROOF; LEAN OPEN |
| HQ-5 | Three realized target values defeat every binary projection | PAPER SKETCH; LEAN OPEN |
| HQ-6 | The refined outcome map factors the stop observation | OPEN |
| HQ-7 | Bounded Turing adapter commutes with replay | OPEN |
| HQ-8 | State the premises transporting diagonal undecidability | OPEN |
| HQ-9 | Reference and silicon receipts agree byte-for-byte | OPEN |

## 10. Claim ceiling

The narrowest current claim is:

> Relative to an operational target that distinguishes completion from refusal
> or productivity from cycling, a binary stopping observation has a witnessed
> projection obstruction.

No theorem here says computation is completely wrong, the world computes by
FPC, the universe is finite, or an arbitrary non-halting execution can be
classified by a finite observer.

## 11. Publication path

1. Mechanize HQ-1 through HQ-6.
2. Build the finite reference interpreter and exhaustive small-state tests.
3. Add the bounded Turing adapter from PO-022.
4. Implement the four-fixture silicon demonstration.
5. Complete a prior-art section distinguishing this application from standard
   operational semantics, process calculi, model checking, and multi-valued
   termination analyses.
6. Publish the narrow theorem and executable witness before making any broader
   cosmological or complexity claim.
