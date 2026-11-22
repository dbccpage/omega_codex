# Constructor computation on a registered equation

One proof applies a registered constructor equation to arbitrary well-typed arguments. The rule in this review concludes typed definitional equality in `Lean4Lean.VEnv.IsDefEq`. It uses the closed branch function stored by the kernel, including any recursive calls the kernel placed in it. Its proof applies to an arbitrary number of constructor fields, motives, minor premises and dependent arguments after the major premise. [Typed instantiation](../../../../../lean4/Owe200/Review/constructor_rules/RuleTelescopes.lean) · [Translation of the actual call](../../../../../lean4/Owe200/Review/constructor_rules/RuleReadings.lean)

## What the theorem takes

Register one closed equation in an ordered reference environment. On the left, the equation abstracts the recursor applied to a constructor over its parameter, motive, minor-premise and field telescope. On the right is the stored branch function. Supply the well-formed telescope and the typing of the open left side. At a particular call, supply a well-formed target context, well-scoped universe levels, a typed substitution for the telescope, and typings for the trailing arguments. The two substitutions can assign definitionally equal terms. [Equation and substitution](../../../../../lean4/Owe200/Review/constructor_rules/RuleTelescopes.lean) · [Three checked registrations](../../../../../lean4/Owe200/Review/constructor_rules/LicensedExamples.lean)

Opening the left lambdas uses typed beta reduction. Applying the closed equation to the fresh variables leaves the whole branch applied to them. Simultaneous substitution then gives the open typed judgment in any ordered extension. Each trailing argument instantiates the dependent codomain before the next argument is checked. The source reader checks the native expression, instantiated branch and assigned type. Its partial syntax comparison permits proved equalities of universe annotations. Success returns the translations of both actual endpoints, their common type and a derivation of their equality. [Universe comparison](../../../../../lean4/Owe200/Review/constructor_rules/LevelAlignment.lean) · [Source reader](../../../../../lean4/Owe200/Review/constructor_rules/RuleReadings.lean)

The reader accepts a lowered constructor pattern that matches structurally up to checked universe equalities. A major premise that first needs unfolding, literal expansion, the K rule or structure eta requires a typed conversion from the original major to the exposed constructor. Proving that conversion for every native call remains part of the host bridge.

The reference reduction first exposes the constructor. It then looks up the stored rule, applies the parameters, motives and minors from the recursor, appends the **last** `nfields` arguments of the constructor, and reapplies arguments following the major premise. The indices determine the type at the major premise. `reference_step` proves the factorization of the pinned Lean4Lean executable for arbitrary pure normalization, inference and comparison callbacks. `checkedStep` couples a successful typed reading to the exact expression this function returns. In a realized two-leaf fork, every valuation of the context gives equal elements of the translated result type. [Field selection](../../../../../lean4/Owe200/Review/constructor_rules/ConstructorDispatch.lean) · [Executable theorem](../../../../../lean4/Owe200/Review/constructor_rules/ReferenceDispatch.lean) · [Typed step and fork interpretation](../../../../../lean4/Owe200/Review/constructor_rules/RuleMeaning.lean)

## Corrected kernel replay

From an empty trust-zero environment, Lean 4.33.1 installed three inductive declarations with zero object axioms. For all seven generated rows the replay built a fresh open call, checked its type, compared the pinned executable output with the stored branch applied to the selected operands, and checked typed equality and weak-head normalization using the corrected native kernel. The list and indexed-tree rows also produced typed reference certificates using the same reader. [Native inputs and checks](../../../../../lean4/Owe200/Review/constructor_rules/NativeRuleReplay.lean) · [Verification receipt](receipt.json)

| Generated recursor | Constructor cases | Recursor / constructor parameters | Motives | Minor premises | Indices | Fields by case | Typed reference entry |
|---|---|---|---:|---:|---:|---|---|
| `List.rec` | `nil`, `cons` | 1 / 1 | 1 | 2 | 0 | 0, 2 | Both cases |
| `IndexedW.Tree.rec` | `sup` | 4 / 4 | 1 | 1 | 1 | 3 | Higher-order recursive case |
| `Thicket.rec` | `leaf`, `grove` | 2 / 2 | 2 | 4 | 0 | 2, 1 | Open |
| `Thicket.rec_1` | `List.nil`, `List.cons` | 2 / 1 | 2 | 4 | 0 | 0, 2 | Open |

For the last row, the major premise is `List.cons (α := Thicket A B) x xs`. Its fields are `x` and `xs`. Dropping two constructor arguments would retain only `xs`. The theorem `Selection.lost_field` proves the length mismatch for any such excess parameter count with at least one field. A separate native call applies `List.rec` to two extra operands, `x : A` and `h : P x`. The native result has type `P x`. [Field-count theorem](../../../../../lean4/Owe200/Review/constructor_rules/ConstructorDispatch.lean) · [Dependent example](../../../../../lean4/Owe200/Review/constructor_rules/NativeRuleReplay.lean)

## Terms and remaining obligation

The target is corrected Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The formal executable theorem uses the Lean4Lean revision targeting 4.33.0-rc2. The two corrected C++ files were compared at rule lookup and argument selection. The native observations exercise that release binary. A proof covering every execution of the corrected C++ implementation remains open. [Corrected selection code](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/kernel/inductive.h#L77-L119) · [Corrected rule lookup](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/kernel/inductive.cpp#L114-L122) · [Pinned reference executable](https://github.com/digama0/lean4lean/blob/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3/Lean4Lean/Inductive/Reduce.lean#L80-L109)

The syntactic instantiation and call reader use external `propext` and `Quot.sound`. The executable correspondence and fork interpretation also report external `Classical.choice`. The fork interpretation assumes `ConLeche.SetTheory V` and a realization of the environment. The intended object environment permits the two standard declarations `propext` and `Quot.sound`. The native experiment used the smaller empty-axiom instance. [Exact theorem dependencies and source pins](receipt.json)

A concrete next declaration is `Thicket A B`, whose `grove` constructor contains a list of smaller thickets. Its generated eliminator uses motives for both a thicket and a list of thickets. The combined reference basis for logic, quotients and lists has no typing derivation for the generated auxiliary head `Thicket.rec_1`, at any universes or type in any well-formed context. Extending that basis requires interpreting the new headers and both mutually dependent recursors, then establishing their closed computation equations in the same model. OWE-200 stays open for all five unrestricted host principles. [Missing-header theorem and native declaration](../../../../../lean4/Owe200/Review/constructor_rules/NativeRuleReplay.lean)

## Replay

Use the corrected Lean binaries and the three upstream source revisions in the receipt. From this directory run

```sh
python3 replay.py /path/to/lean-4.33.1/bin /path/to/lean4lean /path/to/batteries /path/to/con-leche
```

The replay verifies source hashes, compiles the listed imports, checks the recorded dependency queries and native observations, runs mutation controls, and invokes `leanchecker --fresh` on the resulting review module. [Replay driver](replay.py)
