# Propositional extensionality in the two-leaf fork

The published excluded-middle and weak-excluded-middle formulas are each **independent in a reference environment containing the actual `propext` declaration**. This holds for every supplied universe satisfying `ConLeche.SetTheory V`, every finite checked ordinary extension of that environment and every universe arity. It covers all derivations of the pinned Lean4Lean typed equality there. The standard equality and biconditional declarations, their dependent eliminators and their constructor equations have concrete interpretations in the same fork. **OWE-200 remains open for the full permitted corrected Lean 4.33.1 calculus.** [Independence theorem](../../../../../lean4/Owe200/Review/fork_primitives/PrimitiveIndependence.lean) · [Verification receipt](receipt.json)

## What was added to the environment

The earlier fork environment realized `False`, `Or`, their constructors and eliminators. The present construction adds seven headers taken from corrected Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. It also installs the two generated constructor equations. A checked ordinary extension may introduce safe definitions, theorems and opaque declarations whose bodies are typed in the preceding reference environment. [Header installation](../../../../../lean4/Owe200/Review/fork_primitives/ForkHeaders.lean) · [Realization of the computations](../../../../../lean4/Owe200/Review/fork_primitives/ForkComputations.lean)

| Declaration | Interpretation |
|---|---|
| `Eq`, `Eq.refl` | A leaf compares its two restricted elements. At the root both restrictions and the witness tying them together must agree. This is exactly equality of root values. [Identity codes](../../../../../lean4/Owe200/Review/fork_primitives/ForkIdentityCode.lean) |
| `Iff`, `Iff.intro` | A root proof gives equivalence of truth at both leaves and at the root. The two implications supplied to the constructor act at all three worlds. [Biconditional codes](../../../../../lean4/Owe200/Review/fork_primitives/ForkBiconditional.lean) |
| `propext` | Apply those three equivalences to the strict extensionality theorem for small proposition codes. The result inhabits `Eq.{1} Prop P Q`, including equality of the root witnesses. [Object axiom](../../../../../lean4/Owe200/Review/fork_primitives/ForkPropext.lean) |
| `Eq.rec` | For any permitted motive universe, identity makes the endpoints equal and their identity proofs coincide. The supplied branch therefore inhabits the dependent result at the requested endpoint and proof. [Equality elimination](../../../../../lean4/Owe200/Review/fork_primitives/ForkTransport.lean) |
| `Iff.rec` | A proof of the biconditional supplies both erased implications. Apply the branch to those two proofs. The resulting value may be data in any motive universe. [Biconditional elimination](../../../../../lean4/Owe200/Review/fork_primitives/ForkIffElimination.lean) |

For either published name `n`, every `Stream logicalEnv ds F` and every `U`, the checked conclusion is

```lean
(¬ ∃ t, F.HasType U [] t (.const n [])) ∧
(¬ ∃ t, F.HasType U [] t (.app (.const ``Not []) (.const n [])))
```

The root fails to force each whole formula and each terminal leaf forces it. Each closed proof, including a proof of an object negation, would have to restrict along both arrows. The extension theorem preserves the meanings of `False` and `Or` and the defining equations of `Not` and both published names. The semantic result reports external dependencies `propext`, `Classical.choice` and `Quot.sound`. In the displayed object basis the standard `propext` is present and `Classical.choice` is absent. [Environment and theorem](../../../../../lean4/Owe200/Review/fork_primitives/PrimitiveIndependence.lean)

## Corrected native rules that translate

Both constructor computations translate for arbitrary well-typed argument substitutions. Equality elimination also supports the corrected kernel’s K conversion. Given a variable `h : a = a`, the expression `Eq.rec d h` converts to `d` at the dependent type `m a h`. The reference derivation first identifies the proof argument with reflexivity, uses the constructor equation and converts the result type. No additional K equation is installed. The theorem for all three rules translates both endpoints and their assigned type, with type and universe judgments for the arguments as premises. It reports `propext` and `Quot.sound`. [Open constructor judgments](../../../../../lean4/Owe200/Review/fork_primitives/OpenPrimitiveRules.lean) · [K derivation](../../../../../lean4/Owe200/Review/fork_primitives/EqualityK.lean) · [Forward theorem](../../../../../lean4/Owe200/Review/fork_primitives/PrimitiveForward.lean)

For an operand typed at `Iff P Q`, the two raw Lean field projections translate into applications of `Iff.rec`. Each returns the appropriate implication. The reference calculus types both projections, recovers each field on a constructor and reconstructs an arbitrary biconditional from its projections. The typing proof checks the case-function argument against the dependent type expected by the recursor, including β conversion in its result. These theorems also report `propext` and `Quot.sound`. [Projection translation, constructor and η proofs](../../../../../lean4/Owe200/Review/fork_primitives/IffProjections.lean) · [Expected-type checker](../../../../../lean4/Owe200/Review/fork_primitives/ProjectionTyping.lean)

An empty-start, trust-zero replay regenerated the inductives and checked the standard signature of the permitted axiom. It compared the stored recursor branches with independently reified terms. For the constructor and K conversions it checked the closed equality, the equality under fresh binders and the actual open weak-head reduct. For each field it also checked which constructor argument native reduction returns. This last comparison distinguishes the fields even when a typed comparison of proof-valued terms could succeed by proof irrelevance. [Native observations](../../../../../lean4/Owe200/Review/fork_primitives/NativePrimitiveReplay.lean)

## Where the transfer stops

The corrected native stream accepts quotient initialization followed by the standard `Quot.sound`. There `Quot.lift` types at its polymorphic signature. In the displayed reference environment, `missing_quotient_lift` proves that this same constant cannot type at **any** result type in any well-formed context or universe arity. The proof uses the support of an arbitrary typing derivation. The standalone fork quotient construction gives semantic operations on diagrams. Connecting those operations to the full quotient signatures and conversion rule in this realized reference environment is still required. [First missing header](../../../../../lean4/Owe200/Review/fork_primitives/PrimitiveIndependence.lean) · [Native quotient observation](../../../../../lean4/Owe200/Review/fork_primitives/NativePrimitiveReplay.lean)

The reference judgment is Lean4Lean’s `VEnv.IsDefEq` at `67f63b0c818920dfaed2ad07ccff187a6a8fe1e3`, originally pinned to 4.33.0-rc2. Full transfer requires a derivation-preserving translation from **every** permitted corrected-4.33.1 environment and judgment, or a direct interpretation in each separating model. The projection theorem here handles the two fields of `Iff`. Arbitrary inductive declarations and their generated rules remain part of that obligation. Boolean comprehension and the two unique-choice schemata still require the corresponding unrestricted arguments. [Pinned reference judgment](https://github.com/digama0/lean4lean/blob/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3/Lean4Lean/Theory/Typing/Basic.lean#L18-L66)

## Replay

Supply the corrected Lean 4.33.1 binaries and the three read-only upstream source checkouts pinned in the receipt. From this directory run

```sh
python3 replay.py /path/to/lean-4.33.1/bin /path/to/lean4lean /path/to/batteries /path/to/con-leche
```

The driver checks source hashes, rebuilds the imported modules, compares the axiom reports and native observations, and verifies that deliberate changes to the model or the rule translations fail at the specified proofs. It then runs a fresh kernel replay. [Replay script](replay.py) · [Pinned inputs and observed results](receipt.json)
