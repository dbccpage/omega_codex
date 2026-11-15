# Unique choice and binary selection

This addresses the converse to
`Unnamed.binary_selection_implies_unique_choice` from the U0 registration,
at Omega Codex revision `9262b75c23ce3fd12315f6fb8117e0bebab42ca9`.
Both repository principles quantify over index and output carriers in Lean
`Type` (universe zero), with witnesses expressed in `Prop`.

| Claim | Evidence |
|---|---|
| The unrestricted Lean host validates `UniqueChoice → BinarySelection`. | `Owe200.unique_choice_implies_binary_selection_with_classical_choice` depends on `Classical.choice` alone. It obtains a witness from each inhabited subtype and leaves the `UniqueChoice` premise unused. |
| Binary selection has the same strength as existence in `Prop` of a section for every family of propositionally two-element types. | `Owe200.binary_selection_iff_pair_sections` has no axiom dependencies. It embeds a dependent family into its tagged sum in one direction and takes predicate subtypes in the other. |
| The converse fails in the choice-free set interpretation described below. | `UniqueChoice` is true in the model and `BinarySelection` is false, already for a countable family of pairs of sets of reals. This is a relative model argument. |

## The separating instance

Take a transitive ground model $M$ of ZFC with an increasing sequence
of strongly inaccessible cardinals $\kappa_0,\kappa_1,\ldots$ in $M$,
and a generic extension $M[G]$ for the countable forcing of Jech's
second Cohen model. Its symmetric inner model $N$ satisfies ZF and
contains a sequence $(P_n)_{n\in\omega}$ of two-element sets with no
choice function in $N$. Each member of $P_n$ is a set of reals.
The absence of a selector is the conclusion of the symmetric-model
construction. [Jech, *The Axiom of Choice*, §5.4 and Theorem 5.20](https://gwern.net/doc/math/1973-jech-theaxiomofchoice.pdf).

Interpret `Prop` by the two truth values, with one proof object for truth,
and `Type u` by $V_{\kappa_u}^N$. Excluded middle holds in this
interpretation. Countable forcing preserves the
ground inaccessibles in $M[G]$. A name for a cofinal map into $\kappa$
from a smaller ordinal has at most countably many possible values per
coordinate, so its range is bounded in the ground. Names for subsets of
$\mu<\kappa$ can be encoded as subsets of $\mu$ times the forcing
poset, giving fewer than $\kappa$ such names in the ground. This gives
regularity and the strong-limit bound. Ranks are absolute between the
transitive models here. For any
$N$-internal family indexed by $A\in V_\kappa^N$ with values in
$V_\kappa^N$, its values have bounded rank below $\kappa$.
Indeed $|A|<\kappa$ in $M[G]$ and $\kappa$ is regular there. The
dependent products use the functions that belong to $N$. Both their
graphs and the set of all such graphs have bounded rank below $\kappa$.
This rank bound is established in the ambient model and supplies no
selector in $N$.

1. For **unique choice**, take any internal total single-valued predicate
   $R$ on $I\times Y$. By Separation, the set
   $\{(i,y)\in I\times Y\mid R(i,y)\}$ belongs to $N$. Totality and
   single-valuedness make this very set the graph of the required
   function. Its rank keeps it in the interpreted function type.
2. For **binary selection**, take $I=\omega$,
   $Y=\bigcup_{n\in\omega}P_n$, and $R(n,y)$ to mean $y\in P_n$.
   The index, output carrier, and predicate have ranks below the first
   inaccessible. In $N$ each fibre has exactly two distinct elements.
   A witness of the repository's propositional conclusion would be an
   $N$-internal function $f:I\to Y$ with $f(n)\in P_n$, contrary
   to the choice obstruction. The family test therefore fails at the
   very universe level of the Lean statements.

For the semantic rules, use the proof-irrelevant set interpretation in
Carneiro's thesis with the `choice` rule omitted. Propositional
extensionality uses equality of the two truth values. Quotient soundness
uses the equivalence closure of the given relation. Quotient elimination
descends an already invariant function by its single-valued graph.
The quotient construction requires no section.

The inductive interpretation also needs closure under W-types. For
the small index and arity family, bound their ranks below some
$\beta<\kappa$. In $M[G]$, take a regular $\lambda<\kappa$
above $\beta$ and the size of the bounding rank stage. The stage
$V_\lambda^N$ is closed under the tree constructors, since each
internal child function has fewer than $\lambda$ values in the
ambient model. The least closed set can be formed inside $N$ by
intersecting the internal closed subsets of that stage. The constructors
and rank recursion use that bound. These replace the uses of ambient
cardinality in the model's closure arguments. The global choice-function
clause of the interpretation is dropped with its axiom.
[Carneiro, *The Type Theory of Lean*, §6](https://github.com/digama0/lean-type-theory/blob/v1.0/soundness.tex).

## Scope of the pinned replay

The countermodel separates the two statements in the interpreted
choice-free theory. The thesis specifies a formal theory of Lean 3.
The Lean 4 rules for nested inductive types and structure eta require
further soundness cases. The Lean 4.33.0 replay checks the two
declarations above and their axiom dependencies. An end-to-end
soundness transfer to Lean 4 remains open here. The official 4.33.1
release records soundness fixes for the 4.33.0 line.
[Lean4Lean, §1](https://arxiv.org/abs/2403.14064) and
[Lean 4.33.1 release notes](https://lean-lang.org/doc/reference/latest/releases/v4.33.1/).

Run the scoped check with the pinned toolchain from the repository root.

```powershell
pwsh -NoProfile -File operations/cicd/replays/check_u0.ps1 -ChoiceComparison
```

The [Lean source](../../../../lean4/Owe200/ChoiceComparison.lean) imports the registered C2 definitions.
The [axiom census](ChoiceComparison.axioms.txt) is checked after the U0 proof
and mutation replay. OWE-200 remains open for its other host-strength
questions and for the checker-specific transfer.
