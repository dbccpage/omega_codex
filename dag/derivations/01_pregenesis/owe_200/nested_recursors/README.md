# Nested tree and list recursion on the fork

Lean generates two dependent recursors for a tree with constructors `leaf a b` and `grove ts`, where `ts` is a list of smaller trees. In the combined logic, quotient and list environment the previous review found no typing for `Thicket.rec_1`. This review types the auxiliary at its native signature and derives its two constructor equations from ordinary list recursion. Both results of the mutual recursion also commute with restriction in the two-leaf fork. [Source declaration and original missing-header theorem](../../../../../lean4/Owe200/Review/constructor_rules/NativeRuleReplay.lean) · [Verification receipt](receipt.json)

## Why ordinary list recursion suffices for the auxiliary

Let `M t` be the motive for a tree and `N ts` the motive for a list of trees. They may depend on their arguments and may be proof-valued. Write `tree h` for the main recursor with the supplied methods at the head tree. The auxiliary has the following interpretation at an arbitrary list.

```lean
List.rec (motive := N) nil (fun h t ih => cons h t (tree h) ih) ts
```

On the empty list this returns `nil`. On `h :: t` it passes the head, the tail, the tree result at the head and the forest result at the tail to `cons`, in that order. The corrected Lean theorem `pointwise` proves equality with the generated auxiliary at every list by induction. It uses no axioms. [Definition and proof](../../../../../lean4/Owe200/Review/nested_recursors/DefinedForest.lean)

The reference environment installs this fold as a checked definition under the name `Thicket.rec_1`. Its predecessors are the logical, quotient and list basis together with the four headers `Thicket`, `Thicket.leaf`, `Thicket.grove` and `Thicket.rec`. Typechecking the definition uses just those headers. To derive the two auxiliary equations, the proof unfolds the new definition, applies the existing `List.rec` equation to the actual arguments, and uses typed beta reduction. It checks the resulting endpoints and their dependent type against the branch read from the native table. The open nil equation has eight binders and the open cons equation has ten. Closing the binders recovers both stored equations. [Typed derivations](../../../../../lean4/Owe200/Review/nested_recursors/ForestEquations.lean)

For any realization of the four preceding headers in the set-coded fork, `remaining` gives an equivalence. Interpreting the auxiliary by the fold realizes the complete five-header, four-equation environment **if and only if** the main recursor's `leaf` and `grove` equations hold at every universe assignment. The first open model task for this declaration is to give the tree carrier, its constructors and the main recursor meanings in that set universe and establish those two equations. The fold then supplies the auxiliary. The reference derivations use `propext` and `Quot.sound`. The fork realization theorem also uses `Classical.choice` in the metatheory and assumes `ConLeche.SetTheory V`. [Equivalence and its terms](../../../../../lean4/Owe200/Review/nested_recursors/ForestEquations.lean) · [Definition installation](../../../../../lean4/Owe200/Review/nested_recursors/DefinedForest.lean)

## Restriction and substitution

In the description of the fork by diagrams of types, both parameter families may vary over an arbitrary context. Map the labels of each tree along a restriction and map each tree in a forest. The forest map agrees with ordinary `List.map`. If the four methods commute with restriction, simultaneous induction proves that evaluating either recursor commutes with restriction. In the cons case the induction uses the restriction equation at the head tree and the one at the tail list. Both families also commute pointwise with context substitution along a propositionally commuting square.

The resulting eliminators take arguments at each leaf, including arguments with no root preimage. For example, if the first label type grows from `Empty` at the root to `Unit` at a leaf, the leaf has a labelled tree and a singleton forest that cannot be obtained by restriction. The four computation equations, the naturality and substitution proofs, and this example have empty axiom lists. [Displayed fork, eliminators and witness](../../../../../lean4/Owe200/Review/nested_recursors/NestedFork.lean)

## Native and reference checks

The target is Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The reference judgment is `Lean4Lean.VEnv.IsDefEq` at the previously pinned 4.33.0-rc2 revision. The native reader builds each expected constructor call and recursive branch from its bound variables and compares the actual result type, open weak-head result and stored branch. It checks the five generated headers and all four rows after installation in two environments. One has zero object axioms. The second has exactly `propext` and `Quot.sound`. Each run reads the actual reduced expression into a typed reference equality. [Native replay](../../../../../lean4/Owe200/Review/nested_recursors/NestedReplay.lean) · [Rule reader and substitution theorem](../../../../../lean4/Owe200/Review/nested_recursors/NestedRuleTable.lean)

| Recursor | Major premise | Arguments supplied to its method |
| --- | --- | --- |
| `Thicket.rec` | `leaf a b` | `a`, `b` |
| `Thicket.rec` | `grove ts` | `ts`, forest result at `ts` |
| `Thicket.rec_1` | `[]` | Empty-forest method |
| `Thicket.rec_1` | `h :: t` | `h`, `t`, tree result at `h`, forest result at `t` |

The rule reader first types the two sides of each registered computation before adding any of the four equations. Its registration theorem allows arbitrary typed substitutions in ordered extensions. The separate fold derivation above establishes the two auxiliary equations using only the old list computations and the auxiliary definition. OWE-200 remains open for all five unrestricted principles. Full closure requires soundness for permitted derivations in the specified model for each principle. [Corrected release](https://github.com/leanprover/lean4/tree/819816b2e0a3bf405af45ae5c7af2491d8f5bee6) · [Reference judgment](https://github.com/digama0/lean4lean/blob/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3/Lean4Lean/Theory/Typing/Basic.lean#L18-L66)

Run the following command from this directory with the corrected binary and the three upstream checkouts pinned in the receipt. It checks the inputs, compiles the modules, compares the reported dependencies and native observations, runs the negative controls, and invokes the fresh kernel checker.

```sh
python3 replay.py /path/to/lean-4.33.1/bin /path/to/lean4lean /path/to/batteries /path/to/con-leche
```
