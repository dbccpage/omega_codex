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

## The historical kernel and the corrected replay

**OWE-200 remains open for the intended choice-free calculus.** For the
Lean 4.33.0 executable, blanket soundness under the repository's
`{propext, Quot.sound}` policy is false. The 4.33.1 release documents a
kernel defect that allowed a closed proof of `False`. The official
regression checks that every reported axiom of that proof is `propext`.
This places the counterexample within the policy even when
`Classical.choice` is excluded. The historical receipts record which
Omega declarations that executable accepted and the dependencies it
reported. [Lean 4.33.1 release notes](https://lean-lang.org/doc/reference/latest/releases/v4.33.1/)

On the corrected Lean 4.33.1 kernel, a clean build compiled the ten
project modules needed by DER-90, DER-400, DER-402, DER-800, DER-16120
and `Owe200.ChoiceComparison`. A fresh-environment kernel replay passed.
All 86 theorem dependency lists matched their historical records. Of
those declarations, 65 use no axioms, 10 use only `propext`, six use only
`Quot.sound`, and four use both. The remaining theorem is the classical
control above and uses only `Classical.choice`. The supplement identifies
the checked sources and earlier receipts by SHA-256.
[Corrected replay record](evidence/replay_4_33_1.json)

`lean4export`, built with 4.33.1, exported the named theorems and their
dependencies. Both streams contained every requested theorem by name.
ConLeche independently accepted both streams in verified mode. Its counts
include declarations needed by the targets.

| Export | Target theorems | Explicit axioms in the stream | Declarations ConLeche accepted |
|---|---:|---|---:|
| Choice-free targets | 85 | `propext`, `Quot.sound` | 761 |
| Classical control | 1 | `Classical.choice` | 20 |

To reproduce the exports, compile the sources in the record's
`source_build_order` using Lean 4.33.1. Put each module's output at its
module-relative path below an empty object directory. Use that directory
as `LEAN_PATH`. Generate `HostReplay.lean` with one import per
`replay_imports` entry in order, followed by `#print axioms` for each
entry in `declarations`. Compile it in the same environment, compare
the printed dependencies, and run `leanchecker --fresh --verbose HostReplay`.
For each export, pass the target names in record order to
`lean4export HostReplay --`. The classical control is the one target with
`Classical.choice` in its recorded axioms. Check the stream's SHA-256
and run ConLeche at the recorded revision with the listed `checker_args`.
[Revisions, commands and SHA-256 digests](evidence/replay_4_33_1.json)

## What would settle the open question

Carneiro's thesis supplies a set interpretation for the formal theory
of Lean 3. The intended Lean 4 calculus needs explicit rules for
universes, proof irrelevance, quotients and inductive elimination,
including nested inductives and structure η. The transfer requires an
interpretation of those rules with `propext` and `Quot.sound` in the
model used for the claim. Choice in an external semantic argument is
compatible with a choice-free object calculus. The interpretation must
still preserve the absence of a selector inside the separating model.
[Carneiro, *The Type Theory of Lean*](https://github.com/digama0/lean-type-theory/releases/download/v1.0/main.pdf) ·
[Carneiro, *Lean4Lean: Verifying a Typechecker for Lean, in Lean*, TYPES 2025](https://doi.org/10.4230/LIPIcs.TYPES.2025.2)

ConLeche's `model_exists` concludes that a declaration environment accepted
by `checkDecls .verified` has a model in any supplied `V` satisfying its
`SetTheory` interface. The theorem refers to the declarations passed to
that checker. Its classical set interpretation validates principles,
including excluded middle, that OWE-200 also tests in other models.
The main theorem is stated on parsed declarations. The checker separately
specifies what its byte-level frontend reads.
[ConLeche, main theorem at the inspected revision](https://github.com/leanprover/con-leche/blob/cd2eceab2e9b10404c663b468639c8aa99d0d1f2/ConLeche/MainTheorem.lean#L102-L107)

Each unrestricted principle needs either a derivation on its stated
terms or a model of those rules where it fails to establish
unprovability. Independence also requires showing that its negation
cannot be proved. For the proposed converse from unique choice to
binary selection, the specific transfer still needed is to the model
above where unique choice holds and a countable family of pairs has
no selector. Park's *Global Choice without Excluded Middle in Dependent
Type Theory* studies a model that, according to the supplied literature
report, retains global choice and omits propositional extensionality. The
intended Omega fragment retains propositional extensionality.
[Park, arXiv:2610.37498](https://arxiv.org/abs/2610.37498)

## Replaying the historical comparison

Run the scoped check with the pinned toolchain from the repository root.

```powershell
pwsh -NoProfile -File operations/cicd/replays/check_u0.ps1 -ChoiceComparison
```

The [Lean source](../../../../lean4/Owe200/ChoiceComparison.lean) imports the registered C2 definitions.
The [axiom census](evidence/ChoiceComparison.axioms.txt) is checked after the U0 proof
and mutation replay.

DER-16120 adds finite-domain selection, a propositional fork for EM and WLEM, and the diagonal obstruction to a Boolean selector with computably tracked data and classical predicates. The precise fragments and their relation to the full host are in the [derivation report](../../08_spine/ready_obligations_2026_11_20.md#owe-200--logic-of-finite-observations-and-the-host-model-question).

## All five schemata on diagrams over the fork

Take a root with two incomparable leaves. A data type assigns sets to all three worlds and a function along each root-to-leaf arrow. A map of types commutes with those functions. Predicates on $X$ are subdiagrams of $X$, and term contexts use the same construction over a given base diagram. Conjunction and disjunction use componentwise intersection and union. Implication at a world tests every extension of that world. Existential quantification takes the componentwise image of the witness relation. These operations interpret the intuitionistic predicate fragment. One may fix a set-theoretic universe of small sets when specifying which diagrams the external schemata range over.

Both unique-choice schemata hold for arbitrary such data types. Given a total single-valued subdiagram $R\subseteq X\times Y$, at each world $w$ its component $R_w$ is already the graph of a function $f_w:X_w\to Y_w$. For an arrow $u:w\to v$, stability of $R$ sends $(x,f_w(x))$ to $(X(u)x,Y(u)f_w(x))$ in $R_v$. Uniqueness there gives $f_v(X(u)x)=Y(u)f_w(x)$. Thus the graphs fit together into a map. The identical argument works over any base context, and taking $Y$ to be the constant Boolean diagram gives unique choice into Bool. This proof uses single-valued graphs and covers arbitrarily large small domains.

Let $P$ be the subdiagram of the terminal singleton that is inhabited only at the left leaf. At the root neither $P$ nor $\neg P$ holds. The left leaf rules out $\neg P$ and the right leaf forces $\neg P$, ruling out $\neg\neg P$ at the root. This refutes EM and WLEM. A map from the terminal singleton to constant Bool must give the same Boolean at both leaves, so it cannot classify $P$. This refutes Boolean comprehension on a singleton. DER-16120's fork checks implement the truth tests for this instance. The diagram argument establishes the two positive schemata on every indicated object.

| Logical host | EM | WLEM | BoolComp | UniqueChoiceBool | UniqueChoice |
|---|---|---|---|---|---|
| Classical set interpretation above | Holds | Holds | Holds | Holds | Holds |
| Set diagrams over the fork, with subdiagram predicates | Fails | Fails | Fails | Holds | Holds |
| Classical predicate fragment with computably tracked data maps | Holds | Holds | Fails on Nat | Fails on Nat to Bool | Fails on Nat to Bool |

Lean4Lean revision `67f63b0c818920dfaed2ad07ccff187a6a8fe1e3` pins Lean `v4.33.0-rc2`. Its theorem `checkType.WF` translates successful type checking to the project's syntactic typing judgment under its well-formedness premises. Applying the fork or symmetric model would require an interpretation of that judgment in the chosen model and an account of how the intended Omega fragment maps to it. [Toolchain at the inspected revision](https://github.com/digama0/lean4lean/blob/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3/lean-toolchain) · [Statement of checkType.WF](https://github.com/digama0/lean4lean/blob/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3/Lean4Lean/Verify/TypeChecker.lean#L215-L216)

### Soundness target for full closure

The target must specify the choice-free object language, its version, the declaration
environment, universe parameters, local context, and conversion rules. For each derivable
typing judgment in that fragment and each valuation of its context, the interpretation
of the term must inhabit the interpreted type. This transfer is owed for each proposed
model. A claim about the corrected 4.33.1 replay must target that version. The repository
toolchain records the separate 4.33.0 run.

The inspected Lean4Lean theorem concludes `∃ e' ty', c.TrTyping e ty e' ty'` inside
`M.WF` for a successful type check on its 4.33.0-rc2 formalization. Using that judgment
requires a versioned correspondence for the chosen fragment. ConLeche checks a
declaration stream and supplies a theorem about its accepted environment. The packet
contains no equivalence between these judgments. It records no full soundness theorem
for the choice-free host, so OWE-200 stays open. [Lean4Lean theorem](https://github.com/digama0/lean4lean/blob/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3/Lean4Lean/Verify/TypeChecker.lean#L215-L216) · [ConLeche theorem](https://github.com/leanprover/con-leche/blob/cd2eceab2e9b10404c663b468639c8aa99d0d1f2/ConLeche/MainTheorem.lean#L102-L107)
