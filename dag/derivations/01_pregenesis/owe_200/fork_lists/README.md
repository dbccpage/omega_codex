# Dependent list recursion on the two-leaf fork

Lean 4.33.1 generates two computation rules for `List.rec`. The fork interprets its complete type and both rules for every small element type, every dependent motive and every universe assignment. Combined with the quotient and equality declarations, the enlarged Lean4Lean environment still separates excluded middle and weak excluded middle from their respective negations. The interpretation assumes a supplied `ConLeche.SetTheory V`. [List elimination](../../../../../lean4/Owe200/Review/fork_lists/ForkListRecursor.lean) · [Independence theorem](../../../../../lean4/Owe200/Review/fork_lists/ListExtension.lean) · [Verification receipt](receipt.json)

## What recurses

A list at the root is a finite sequence of elements at the root. Its left and right lists are obtained by restricting each of those same elements. The common witness records the whole sequence, including the witnesses of its elements. The proof gives a bijection between well-typed finite sequences and members of the root list carrier. The leaf list carrier contains every finite sequence of elements at that leaf, including sequences with no lift to the root. The codes of length n form a small set. The union over the set of natural numbers stays at the element universe. [Finite list codes](../../../../../lean4/Owe200/Review/fork_lists/FiniteListCodes.lean) · [Fork carrier](../../../../../lean4/Owe200/Review/fork_lists/ForkListCarrier.lean)

Given a motive M, base z and step s, recursion yields an element of M(q) for every list q. On an empty list the value is z. On a list with head x and tail t, the value is s applied to x, t and the recursive result at t. Restriction of this dependent fold is the fold of the restrictions. These laws apply with data-valued and proof-valued motives. [Fold and restriction](../../../../../lean4/Owe200/Review/fork_lists/ForkListFold.lean) · [Native type headers](../../../../../lean4/Owe200/Review/fork_lists/ForkListHeaders.lean) · [Both computations at the root and each leaf](../../../../../lean4/Owe200/Review/fork_lists/ForkListComputations.lean)

The forward theorem translates the native redex, the branch and the motive at the constructor into typed definitional equality. It takes well-scoped translations of the two universe levels and typed, definitionally equal argument spines. A separate theorem handles a major premise already known equal to a constructor and transports the result to the motive at the original major. The corrected kernel replay checks the two *stored* recursor branch bodies, their arities, all four signatures, and the weak-head reductions in open local contexts. [Forward rules](../../../../../lean4/Owe200/Review/fork_lists/ListForward.lean) · [Native observations](../../../../../lean4/Owe200/Review/fork_lists/NativeListReplay.lean)

## Extending the reference environment

Two ordered reference environments can be joined when overlapping names carry equal signatures. When their symbol interpretations agree on those names at all level assignments, the combined model preserves the meanings from both environments and satisfies every equation from each. The theorem applies to arbitrary reference declarations whose interpretations have been supplied. In particular, the verified list module can be added to any realized fork environment with its four names fresh. [General proof](../../../../../lean4/Owe200/Review/fork_lists/CompatibleEnvironments.lean) · [List extension and preservation under ordinary declarations](../../../../../lean4/Owe200/Review/fork_lists/ListExtension.lean)

Every ordered Lean4Lean environment has finite name support. For any one such environment, a fresh safe alias for `Prop` has a checked declaration stream and a typed unfolding in an extension, while the original environment has no typing for the new name in any well-formed context. This proves why a name-preserving translation of arbitrary declaration streams needs to extend its reference environment. It places no restriction on translations that inline a definition. [Finite support and fresh declaration](../../../../../lean4/Owe200/Review/fork_lists/FiniteNameSupport.lean)

The object environment contains the standard `propext` and `Quot.sound`. The syntactic translations and the generic ordered-environment and realization theorems report `propext` and `Quot.sound`. The concrete fork construction and its independence theorem also use `Classical.choice` in the metatheory. The separate selection review gives the corrected-host result for dependent families of subsingletons and the constraint on applying this set interface to the symmetric model. [Selection and the model boundary](../internal_selection/README.md)

## Replay and open judgment

Run the following from this directory with the corrected Lean binaries and the three source checkouts pinned in the receipt.

```sh
python3 replay.py /path/to/lean-4.33.1/bin /path/to/lean4lean /path/to/batteries /path/to/con-leche
```

OWE-200 remains open for the full corrected host. Its conclusion needs a model-specific interpretation of every permitted native declaration and typed conversion, including arbitrary inductive families and their generated rules. The case for lists and the environment join remove two parts of that obligation. The tracked and symmetric interpretations have different function spaces. [Corrected Lean target](https://github.com/leanprover/lean4/tree/819816b2e0a3bf405af45ae5c7af2491d8f5bee6) · [Pinned reference judgment](https://github.com/digama0/lean4lean/blob/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3/Lean4Lean/Theory/Typing/Basic.lean#L18-L66)
