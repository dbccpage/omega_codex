# Observation and computation

**Statement** A report preserves a target answer on its attained fibers exactly when the answer is constant on each fiber. The decoder's computational cost is a further question.

**Holds On (Terms)** A fixed record set, report, target answer, input representation and cost measure.

**Discharges / Extends** The identity report preserves every answer and leaves its computation to the decoder. Finite presentation and halting examples specify candidate distinctions for further fixtures.

**Counterexamples / Excluded Scope** countermodel: a completion and a refusal can share a stopping report and differ on whether a result exists. obstructs: recovering that operational answer from the stopping bit alone.

**Lean / Rust / Receipt Pointers** [Report descent Lean](../../../fm/lean/ReportDescent.lean) · [Halting source ledger](../sources/023_halting_as_a_non_faithful_quotient/halting_as_a_non_faithful_quotient_claim_ledger.md). The examples are model-dependent and need executable fixtures.

A computational record can be compressed without preserving every question about the run. Let $q$ map a behavior to a report and let $a$ ask a specified operational question. A decoder on attained reports exists when $a$ is constant on every fiber of $q$. A pair with the same report and different answers proves failure for that particular $q$ and $a$.

## Finite presentations and execution reports

The finite-presentation proposal describes states and transitions with declared rules and receipts. It distinguishes completion, refusal, resource exhaustion, awaiting input, quiescence, cycling and productive continuation. These distinctions require a concrete representation and transition semantics before they can be executed or checked. A family of finite prefixes can describe potential extension. Establishing productive infinite behavior requires an extension law or another witness beyond any one finite prefix. [PO-022](../sources/022_finite_presentation_calculus_for_computation/finite_presentation_calculus_for_computation.md)

The halting proposal maps behaviors to a binary stopping observation. A completed run and a refused run can both produce “stopped” while answering differently when asked whether a result was produced. A cycling run and a productive non-stopping run can share the other report while answering differently when asked about productive progress. These are witness patterns for the specified questions. A concrete machine model and fixtures are needed to execute them. [PO-023](../sources/023_halting_as_a_non_faithful_quotient/halting_as_a_non_faithful_quotient.md)

## Information and work

Preserving the answer on report fibers establishes existence of a decoder on the attained reports. It leaves the cost of constructing the report and evaluating the decoder to be established. The identity report preserves every answer, while it can leave the original computation entirely to the decoder. Thus a proposed computational improvement needs an encoding, a uniform algorithm, an input family and a total cost bound, including failed searches and verification. [Report descent](../../../fm/lean/ReportDescent.lean)

An operational distinction between types of non-stopping behavior does not itself establish a new undecidability theorem. Such a theorem needs an effective reduction, the encoding of inputs and outcomes, and proof that the reduction preserves the decision question. The original source ledgers retain these open obligations. [PO-022 ledger](../sources/022_finite_presentation_calculus_for_computation/finite_presentation_calculus_for_computation_claim_ledger.md) · [PO-023 ledger](../sources/023_halting_as_a_non_faithful_quotient/halting_as_a_non_faithful_quotient_claim_ledger.md)
