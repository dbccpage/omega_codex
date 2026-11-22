# Quotients and unique choice in a tracked interpretation

A quotient can preserve the program computing a function even in an interpretation where unique choice fails. The difference can be tested on one graph. Every input has exactly one Boolean satisfying the graph predicate. Both projections are computable, but a single program computing that Boolean on every input would contradict its own output. Quotient elimination starts with an existing program on representatives, and the proof shows that the very same program descends to the quotient. [Graph and failure of descent](../../../../../lean4/Owe200/AssemblyLogic.lean) · [Quotient calculation](../../../../../lean4/Owe200/AssemblyQuotient.lean) · [Verification receipt](receipt.json)

## What the five formulas say here

An assembly consists of a small underlying type and, for each element, an inhabited set of programs that represent it. A function belongs to a data function type if one program takes every realizer of every input to a realizer of the corresponding output. A proof of a true proposition has an erased representation. Any predicate is representable as a map to the indiscrete assembly of propositions. Existential truth means ordinary propositional existence. For this review, the metatheory supplies excluded middle for predicates. [Families, products and proposition codes](../../../../../lean4/Owe200/AssemblyFamilies.lean)

| Published principle | Set-valued fork | Tracked assemblies with classical predicates | Ordinary classical interpretation |
|---|---|---|---|
| Excluded middle | Fails | Holds | Holds |
| Weak excluded middle | Fails | Holds | Holds |
| Boolean comprehension | Fails | Fails | Holds |
| Unique choice into Bool | Holds | Fails | Holds |
| Unique choice | Holds | Fails | Holds |

The assembly relation is represented at the actual curried predicate type. A witness to a choice conclusion belongs to the tracked data function type. The five definitions have typed unfoldings in the checked declaration environment. The theorem `published_verdict` connects their complete translated bodies to the assembly verdicts. The classical column uses witnesses to the published Lean statements with `Classical.choice` available. The fork column uses set-valued diagrams. This gives a positive and a negative interpretation for each formula at the level of the checked fragments. [Assembly verdicts, source matches and classical witnesses](../../../../../lean4/Owe200/Review/tracked_quotient/TrackedVerdicts.lean) · [Fork verdicts and corrected declaration replay](../checked_environment/README.md)

## The diagonal and the failed image rule

Use finite program syntax itself as the input type. Evaluation is deterministic. Lean proves that a finite evaluation derivation exists exactly when running the fuel-bounded interpreter succeeds for some fuel. Bits have distinct output representations. If a program represents a map to Bool, its behavior on each input determines that map's Boolean value. [Evaluator, equivalence and determinism](../../../../../lean4/Owe200/AssemblyPrograms.lean)

For a program `e`, define the predicate “`e` does not return true on input `e`.” A Boolean `b` satisfies the graph when this predicate is equivalent to `b = true`. External excluded middle proves existence and uniqueness of such a Boolean for each input. A uniform tracker for a selecting function would, on its own input, return true exactly when it does not return true. The proof that this tracker is impossible does not require excluded middle. The published schemata quantify over every small input type, so this single type suffices. [Totality, uniqueness and diagonal contradiction](../../../../../lean4/Owe200/AssemblyLogic.lean)

Both projections from this graph are tracked by actual programs. The bit projection is constant on the fibers of the input projection. If the input projection coequalized its kernel pair, that bit projection would factor through the input assembly. The theorem `graph_image_obstruction` rules out such a factorization. Thus interpreting this particular classical existential as a full regular image in the same category fails. Prop-valued existential elimination is separately verified for the erased predicates. [Projection test](../../../../../lean4/Owe200/AssemblyLogic.lean) · [Prop-valued elimination](../../../../../lean4/Owe200/AssemblyFamilies.lean)

## The quotient rule that succeeds

A realizer of a quotient class is a program realizing some representative in the class. For an arbitrary relation and a context-dependent invariant map, `same_tracker` proves that its original tracker computes the descended function on classes. The semantic proof opens a representative witness inside a proposition. The running program receives the same input codes throughout. The constructor computation and substitution equations hold by reflexivity, including conversion when the branch returns a type code. The model also interprets `Quot.sound`, induction into a proposition, and the erased representation of a quotient whose carrier is a proposition. [Constructor, soundness, lifting, induction and Prop case](../../../../../lean4/Owe200/AssemblyQuotient.lean)

Corrected Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` replayed equality, the native quotient declaration, its soundness axiom and the two independent endpoint terms from an empty trust-zero environment. All five signatures for equality and the quotient primitives, both translated endpoints and their common type match the pinned Lean4Lean quotient installation. The equation is well typed before installation and gives typed definitional equality at every well-scoped universe assignment in every extension preserving the declarations. [Native replay](../../../../../lean4/Owe200/Review/tracked_quotient/NativeQuotientRule.lean) · [Ordered environment and typing theorem](../../../../../lean4/Owe200/Review/tracked_quotient/QuotientJudgment.lean)

## What remains for OWE-200

To lift any negative row to unprovability, an arbitrary proof in the permitted corrected calculus must denote a member of the proposition in the model for that row. The conditional theorem `no_target_proof_if_sound` states this requirement for the assembly cases. The checked model interprets dependent products, proof-irrelevant predicates, dependent Boolean elimination and the indicated quotient rules. A general interpretation of native inductive declaration streams and their conversions is still owed in this model. The fork has its own corresponding obligation. Independence also requires soundness in an interpretation where the statement holds to rule out a proof of its negation. [Typed target and conditional transfer](../../../../../lean4/Owe200/Review/tracked_quotient/TrackedVerdicts.lean) · [Corresponding conditional for the fork](../../../../../lean4/Owe200/Review/checked_environment/CountermodelTransfer.lean)

The five assembly verdicts under the explicit excluded-middle premise, their published-body match and the diagonal obstruction report no `Classical.choice` dependency. The three queries that report it are the classical positive control, the theorem combining both polarities, and the conditional about the operational target judgment. That conditional uses the previously audited native judgment and conversion theorem. Quotient descent with the same tracker, constructor β and substitution each report no axioms. [All 38 dependency reports](receipt.json)

## Replay

Run the following command from this directory. The driver pins 37 upstream Git blobs and 24 project sources. It checks the 38 dependency lists, native observations and four deliberate changes, then runs a fresh kernel replay. The four assembly mathematics modules also compiled on the repository-pinned 4.33.0 with identical results for their 27 queries. [Driver](replay.py) · [Corrected Lean source](https://github.com/leanprover/lean4/tree/819816b2e0a3bf405af45ae5c7af2491d8f5bee6) · [Lean4Lean source](https://github.com/digama0/lean4lean/tree/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3) · [Batteries source](https://github.com/leanprover-community/batteries/tree/76e1c118b0700b4ceafe99532e887d6431625e1a)

```sh
python3 replay.py /path/to/lean-4.33.1/bin /path/to/lean4lean /path/to/batteries
```
