# Corrected declaration checking and the five fork formulas

All five published definitions unfold at `Prop` in corrected Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The same five bodies have typed unfoldings in one ordered Lean4Lean environment. Matching the entire translated bodies against independently quoted formulas gives the following verdicts in the set-valued fork. OWE-200 remains open for the unrestricted calculus. [Five typed unfoldings](../../../../../lean4/Owe200/Review/checked_environment/FivePrinciples.lean) · [Formula match and fork proofs](../../../../../lean4/Owe200/Review/checked_environment/ForkSchemas.lean) · [Verification receipt](receipt.json)

| Published principle | At the root of the two-leaf fork | Reason |
|---|---|---|
| Excluded middle | Fails | A proposition true only at the left leaf is undecided at the root. |
| Weak excluded middle | Fails | The left leaf rules out its negation at the root. The right leaf rules out its double negation there. |
| Boolean comprehension | Fails | A Boolean characteristic function on the singleton would have to give both leaves the same value. |
| Unique choice into Bool | Holds | The unique Boolean outputs at the three stages commute with restriction. |
| Unique choice | Holds | For any two small diagrams, single-valuedness at a leaf identifies the restricted root output with the leaf output. |

The last two rows describe ordinary sets and their functions as components. Lean proves without axioms that each unique-choice schema on the fork is equivalent to the corresponding schema for the underlying sets. The unconditional proofs use ambient `Classical.choice` to obtain component functions. Gluing them uses only their graphs and uniqueness. The proof of all three negative rows has no axiom dependencies. [Component sections, naturality and axiom queries](../../../../../lean4/Owe200/Review/checked_environment/ForkSchemas.lean)

## The version-matched judgment

`Judgment seed ds U Γ t u A` requires the corrected release, an empty kernel environment at trust level zero, and a successful trace for the declaration stream `ds`. Every step calls the native kernel’s checked declaration entry point. Its policy permits safe declarations and recognizes the two primitive axioms `propext` and `Quot.sound` by name, universe arity and type. It also checks the introductions of `Eq`, `Iff` and the quotient primitives on which those types depend. The telescope is checked in order. Both endpoints must type-check at `A` and their native comparison must succeed. The executable entry point constructs its own empty environment. [Judgment, trace and policy theorems](../../../../../lean4/Owe200/Review/checked_environment/TargetEnvironment.lean) · [Telescope and endpoint checks](../../../../../lean4/Owe200/Review/corrected_host/KernelObservations.lean) · [Corrected native declaration API](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/Lean/Environment.lean#L295-L298)

The replay installed 18 declarations from scratch. Twelve suffice for the five formula unfoldings. The other six exercise a transparent definition, a theorem, an opaque body, the quotient primitive and the two permitted axioms. The checker rejected changed primitive signatures. A separately checked opaque declaration relying on `Classical.choice` could not be installed from the permitted dependencies. The five source definitions themselves each report an empty axiom list. A separate query on the native declaration API itself reports `Classical.choice` among its Lean dependencies. [Native replay](../../../../../lean4/Owe200/Review/checked_environment/NativeReplay.lean) · [Actual commands and observations](receipt.json)

## The forward result and its limit

For any finite stream of ordinary declarations accepted by the proof-producing check, the translated body is typed in its preceding virtual environment. Installation preserves prior typed equalities. A transparent definition unfolds at every well-scoped universe instantiation and in every context. Installing a theorem or opaque body contributes its new constant with the previous conversion rules. The body checker handles variables, sorts, constants, application, lambdas and dependent products. Every successful result contains an actual `VEnv.HasType` derivation. These proofs report only `propext` and `Quot.sound`. [Declaration rules](../../../../../lean4/Owe200/Review/checked_environment/OrdinaryDeclarations.lean) · [Body certificates](../../../../../lean4/Owe200/Review/checked_environment/BodyCertificates.lean) · [Stream theorem](../../../../../lean4/Owe200/Review/checked_environment/CertifiedStream.lean)

For the six inductive types used by the formulas, the translation checks the type former and constructor signatures. The corrected kernel installs the actual declarations and their recursors. The virtual header proof establishes `Ordered`. The complete Lean4Lean declaration judgment `VDecl.WF` at the cited rc2 revision reports `sorryAx` through the unfinished general inductive cases. The adapter’s dependency lists record that explicitly. [Adapter and dependency queries](../../../../../lean4/Owe200/Review/checked_environment/DeclarationJudgment.lean) · [Unfinished inductive definitions](https://github.com/digama0/lean4lean/blob/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3/Lean4Lean/Theory/Inductive.lean#L5-L7)

To infer unprovability from the three failed rows, the remaining theorem must send an arbitrary permitted proof term to an inhabitant of its interpreted type in the fork. `conversion_sound` proves closure under symmetry, transitivity and changing the assigned type once the successful native judgments are sound at the chosen valuation. `no_proof_at_refuted_schema` states the resulting conditional for streams containing the original logical declarations. Positive truth on this fork supplies a model verdict for both unique-choice principles. Their unrestricted status also requires the other separating models or a derivation. [Typed conversion](../../../../../lean4/Owe200/Review/checked_environment/ConversionClosure.lean) · [Conditional countermodel theorem](../../../../../lean4/Owe200/Review/checked_environment/CountermodelTransfer.lean)

## Reproduce

Run this in the directory containing the review, with the corrected release and the pinned source checkouts. The replay checks 39 upstream Git blobs and 19 project source files, compares 54 dependency lists and the native observations, tests two deliberate changes, and runs a fresh kernel replay. [Replay script](replay.py) · [Lean4Lean revision](https://github.com/digama0/lean4lean/tree/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3) · [Batteries revision](https://github.com/leanprover-community/batteries/tree/76e1c118b0700b4ceafe99532e887d6431625e1a)

```sh
python3 replay.py /path/to/lean-4.33.1/bin /path/to/lean4lean /path/to/batteries
```
