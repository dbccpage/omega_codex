# Indexed tree elimination on the two-leaf fork

Corrected Lean 4.33.1 and the fork interpretation agree on the dependent constructor computation for an indexed family of well-founded trees. The Lean4Lean result is a derivation of typed definitional equality in an ordered environment. In the fork, the two sides give the same value at the root and at both leaves for every valuation of the rule. OWE-200 stays open for arbitrary permitted proof terms. [Typed substitution theorem](../../../../../lean4/Owe200/Review/indexed_w/TreeConversion.lean) · [Fork interpretation of the native equation](../../../../../lean4/Owe200/Review/indexed_w/TreeRuleMeaning.lean) · [Verification receipt](receipt.json)

## The rule

Fix a small type of indices `I`. An index `i` has a type of node shapes `S i`. A shape `s` has positions `P i s`, and each position `p` determines its child's index `next i s p`. A node is `sup i s kids`, where `kids p` is a tree at that child index. All four parameters may vary. The motive `M i t` may depend on both the index and the tree and may live in an independent sort, including `Prop`. With minor premise `b`, the native equation is

```
rec b (sup i s kids) ≡ b i s kids (fun p => rec b (kids p))   at   M i (sup i s kids)
```

Lean generated a single recursor rule for this declaration. Replaying the tree and both independent endpoint definitions from an empty kernel environment at trust level zero reproduced its headers and its stored right-hand side. The replay checked the type and conversion of the two lambda terms, then opened all nine binders and checked the type and conversion again. The motive and data universes have opposite parameter order in the recursor and in the endpoint definitions. The comparison explicitly accounts for that order. [Tree, endpoints and native β theorem](../../../../../lean4/Owe200/IndexedW.lean) · [Kernel replay and metadata checks](../../../../../lean4/Owe200/Review/indexed_w/NativeTreeRule.lean)

The virtual environment installs the three native headers in dependency order. A proof-producing inference check types both endpoints before the equation is installed. Weakening, application to a fresh variable and β open the closed equation. Universe instantiation and simultaneous substitution then give `substituted_iota` for two definitionally equal argument spines in every ordered extension of that environment. This gives the actual `Lean4Lean.VEnv.IsDefEq` judgment at its dependent result type. [Extraction and telescope](../../../../../lean4/Owe200/Review/indexed_w/TreeRuleData.lean) · [Derivation](../../../../../lean4/Owe200/Review/indexed_w/TreeConversion.lean)

## Why the root tree includes its restrictions

A position may exist at a leaf even when it has no preimage at the root. Consequently a constructor argument at the root specifies its children at every leaf position as well as at every root position. For a root position, restricting its child must agree with the selected leaf child after transport along the child-index equation. The root tree stores this boundary and a witness indexed by that boundary. Restriction just selects a leaf tree. Every compatible family of children is recovered from this representation. [Tree family, constructor and formation under substitution](../../../../../lean4/Owe200/ForkIndexedW.lean)

Dependent induction computes each child value together with its restriction equation. The minor premise can therefore use the induction hypotheses at the root and at every leaf. This proves constructor β, naturality, uniqueness of the fold, and stability under substitution of the entire problem, including the signature, motive and minor premise. An explicit comparison recognizes both translated native expressions at the common motive type and evaluates them as one natural answer. [Eliminator and uniqueness](../../../../../lean4/Owe200/ForkIndexedWElimination.lean) · [Expression comparison](../../../../../lean4/Owe200/Review/indexed_w/TreeRuleMeaning.lean)

In the checked example the root has no positions. Each leaf gains one child at the opposite Boolean index, carrying a Boolean label. A fold can read either leaf label. Erasing the leaf children gives the same ordinary root tree for all labels. The theorem `no_pointwise_fold` proves that no function on this erased tree can reproduce the indicated fold. [Example and impossibility proof](../../../../../lean4/Owe200/ForkIndexedWWitness.lean)

## Terms and dependencies

The result covers this native family with arbitrary small signature parameters, its constructor and its dependent recursor. Full closure still requires an interpretation of every declaration and conversion used by an arbitrary permitted corrected-kernel proof in the particular model that separates the principle. For example, a general translation must explain how a native mutual or nested inductive declaration and its generated recursor rules receive their interpretation. The fork computation above supplies one such family. The five schema-level verdicts are recorded in the preceding review. [Declaration scope and fork verdicts](../checked_environment/README.md)

Of the 25 queries for this slice, 11 report no axioms, five report only `Quot.sound`, and nine report `propext` and `Quot.sound`. Native and fork constructor β, naturality of elimination, and both substitution equations for fork formation and elimination report no axioms. The two fold uniqueness proofs use functional extensionality, which reports `Quot.sound`. The proof about the reified native equation and the typed syntactic substitution theorem report both permitted axioms. [Per-theorem dependencies](receipt.json)

## Replay

Run this command from this directory with the corrected binary release and the two source checkouts. It verifies 37 upstream Git blobs and 17 project sources, compares the axiom lists and native observations, and invokes `leanchecker --fresh`. The three controls substitute the parent index for the recursive child index, read the opposite leaf, and compare the stored right-hand side to the unreduced left-hand side. All four native tree and fork mathematics modules also compiled on the repository-pinned 4.33.0 with the same 16 dependency lists. [Replay driver](replay.py) · [Corrected release](https://github.com/leanprover/lean4/tree/819816b2e0a3bf405af45ae5c7af2491d8f5bee6) · [Lean4Lean sources](https://github.com/digama0/lean4lean/tree/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3) · [Batteries sources](https://github.com/leanprover-community/batteries/tree/76e1c118b0700b4ceafe99532e887d6431625e1a)

```sh
python3 replay.py /path/to/lean-4.33.1/bin /path/to/lean4lean /path/to/batteries
```
