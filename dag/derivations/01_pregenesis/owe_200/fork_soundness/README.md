# Excluded middle and weak excluded middle in the two-leaf fork

The published excluded-middle and weak-excluded-middle propositions are each **independent in the reference environment constructed here**. Neither the proposition nor its negation has a closed proof term. This holds after every finite extension by ordinary declarations whose bodies type-check in the preceding environment. The proof interprets the entire reference equality judgment in one concrete fork and assumes a set universe satisfying `ConLeche.SetTheory V`. **OWE-200 remains open for the full choice-free calculus of corrected Lean 4.33.1.** [Two-sided independence theorem](../../../../../lean4/Owe200/Review/fork_soundness/ForkIndependence.lean) · [Verification receipt](receipt.json)

| Published name | Witness against a proof at the root |
|---|---|
| `WitnessedDifference.LocatedCellPrices.EM` | Take *P* true only at the left leaf. The right leaf prevents the root from forcing *P*. The left leaf prevents it from forcing ¬*P*. |
| `WitnessedDifference.ApartnessSchemaPrices.WLEM` | The left leaf forces *P*, so the root cannot force ¬*P*. The right leaf forces ¬*P*, so the root cannot force ¬¬*P*. |

Disjunction at the root requires one disjunct there. These witnesses can therefore be applied to a *putative proof term* of either named universal formula. Soundness would give a root proof of the corresponding disjunction, contradicting the witness. [Fork propositions](../../../../../lean4/Owe200/Review/fork_soundness/ForkPropositions.lean) · [Disjunction and its constructors](../../../../../lean4/Owe200/Review/fork_soundness/ForkDisjunction.lean) · [Application to the published terms](../../../../../lean4/Owe200/Review/fork_soundness/ForkVerdicts.lean)

At a terminal leaf every small proposition is decided. Both **universally quantified** formulas therefore hold there. A root proof of the negation of either formula would restrict to a function from its inhabited interpretation at that leaf to the empty interpretation of `False`. The two arguments give both halves of independence in the same model. [Terminal truth and impossibility of either negation](../../../../../lean4/Owe200/Review/fork_soundness/ForkIndependence.lean)

## Soundness on the three worlds

The root has two outgoing arrows to independent leaves. A type at the root specifies two sets of leaf elements and, for each pair `(l, r)`, a set of witnesses for root elements with those restrictions. Thus a root element is a triple `(l, r, w)`. Either leaf can acquire an element which has no root witness. A dependent function supplies a function on **every** argument at each leaf and maps each actual root argument into the fibre over the two leaf results. This supplies the missing terms for abstraction congruence and η under restriction. The universe of these types supports Lean’s impredicative product level `imax`. [Universes and witnesses](../../../../../lean4/Owe200/Review/fork_soundness/ForkUniverse.lean) · [Dependent functions](../../../../../lean4/Owe200/Review/fork_soundness/ForkFunctions.lean)

For every ordered reference environment with realized declarations, every well-formed telescope, every universe assignment and every valuation of that telescope, `typed_equality_sound` sends `E.IsDefEq U Γ t s A` to equality of the two denotations and membership in the interpretation of `A`. Reflexivity yields `HasType` soundness. The proof covers all 13 constructors via Lean4Lean’s strengthened judgment. At a binder it applies soundness at each leaf to arbitrary arguments there. The evaluation lemma proves that restricting syntax to either leaf commutes with evaluation, including under a binder. [Restriction of evaluation](../../../../../lean4/Owe200/Review/fork_soundness/ForkEvaluation.lean) · [Induction on typed equality](../../../../../lean4/Owe200/Review/fork_soundness/ForkSoundness.lean)

## The environment at which the verdict holds

The basis realizes the type formers `False` and `Or`, both `Or` constructors, the dependent eliminators `False.rec` and `Or.rec`, and both constructor equations of `Or.rec`. Empty elimination works at every motive universe. Disjunction elimination works at its dependent propositional motive. The three transparent definitions come from the actual declarations for `Not`, `EM` and `WLEM`. For each additional safe ordinary definition, theorem or opaque declaration, the installer interprets its body in the preceding environment and preserves the meanings of older names. [Source basis](../../../../../lean4/Owe200/Review/fork_soundness/LogicalBasis.lean) · [Eliminator meanings](../../../../../lean4/Owe200/Review/fork_soundness/ForkEliminators.lean) · [Declaration extensions](../../../../../lean4/Owe200/Review/fork_soundness/ForkDeclarations.lean)

Precisely, for every supplied set universe, every `Stream replayed ds F`, every universe arity `U` and either name `n`, the conclusion is

```lean
(¬ ∃ t, F.HasType U [] t (.const n [])) ∧
(¬ ∃ t, F.HasType U [] t (.app (.const ``Not []) (.const n [])))
```

This quantifies over **every derivation** of the reference judgment in those environments, including derivations the partial source checker cannot find. The soundness and nonderivability theorems report external dependencies `propext`, `Classical.choice` and `Quot.sound`. The displayed object basis introduces no primitive axioms. The semantic `prop_ext` theorem gives strict equality of small proposition codes from equivalence at the root and both leaves. Interpreting the object declarations `propext` and `Quot.sound`, their types and computational dependencies in the same environment is further work. [Proposition extensionality](../../../../../lean4/Owe200/Review/fork_soundness/ForkPropositions.lean) · [Exact environment and conclusion](../../../../../lean4/Owe200/Review/fork_soundness/ForkRecursorRules.lean)

## Forward translation from corrected Lean

For either `Or.rec` constructor and arbitrary arguments in a well-formed context, `native_iota_forward` translates the native redex, its selected branch and their dependent type. Its premises give typed translations of the two propositions, motive, both branches and constructor field. Its conclusion is the actual reference derivation of the constructor equation. Lean reports `propext` and `Quot.sound` for this syntactic theorem. A second theorem gives fork soundness for every source conversion accepted by the partial certificate checker. [Forward translation](../../../../../lean4/Owe200/Review/fork_soundness/ForkSource.lean)

An empty-start, trust-zero replay in corrected Lean `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` independently regenerated the two inductives. It matched the dependent headers, both stored right-hand sides, both closed constructor equations and their open, six-binder forms. It also matched the complete bodies and typed unfoldings of the published definitions and the unfoldings of their negations to functions into `False`. Comparing the stored right-hand sides checks the selected branch even though the result type is proof-irrelevant. [Native replay](../../../../../lean4/Owe200/Review/fork_soundness/NativeForkReplay.lean)

The reference judgment comes from Lean4Lean at `67f63b0c818920dfaed2ad07ccff187a6a8fe1e3`, originally pinned to 4.33.0-rc2. Full transfer still requires an interpretation of **every** permitted corrected-4.33.1 derivation in the required separating model. The two constructor rules supply induction steps when the arguments translate. Completeness of the translation for arbitrary permitted native declarations, projections and conversions remains open. Boolean comprehension and the two unique-choice schemata also require their respective full soundness arguments. [Reference judgment](https://github.com/digama0/lean4lean/blob/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3/Lean4Lean/Theory/Typing/Basic.lean#L18-L66)

## Replay

Use the corrected 4.33.1 release binaries and the read-only source revisions in the receipt. From this directory run

```sh
python3 replay.py /path/to/lean-4.33.1/bin /path/to/lean4lean /path/to/batteries /path/to/con-leche
```

The driver checks the upstream Git blobs, the local source hashes and the exact ConLeche sources supplied to the compiler after compatibility renames. It compiles the project with warnings as errors, compares the printed dependencies and native observations, exercises eight negative controls, then invokes `leanchecker --fresh`. [Replay script](replay.py) · [Revisions, commands and observed results](receipt.json)
