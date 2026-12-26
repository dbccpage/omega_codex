# OWE-200 · Which logical principles follow without choice?

[Registered proof modules](../../../../lean4/Owe200) and [review sources](../../../../lean4/Owe200/Review) contain the Lean inputs. Each review’s replay command reconstructs its recorded directory layout in a temporary directory.

OWE-200 asks what Lean 4.33.1 can prove when declarations may depend on `propext` and `Quot.sound` and their dependencies must exclude `Classical.choice`. It covers excluded middle, weak excluded middle, Boolean comprehension, and two forms of unique choice (Boolean or arbitrary outputs). Boolean comprehension asks whether every predicate has a Boolean-valued test. Unique choice asks whether a proof that each input has exactly one output supplies a function selecting those outputs.

The five unrestricted verdicts remain open. To use a countermodel to rule out a proof, every permitted derivation of a typed equality must preserve its meaning in that model. The latest review establishes the auxiliary forest recursion for one nested tree declaration. Constructing the main tree recursor in the set-coded fork and checking its two constructor equations is the next step for that declaration. [Nested recursor review](nested_recursors/README.md) · [Receipt](nested_recursors/receipt.json)

For the exact native judgment, the five model verdicts, and the two tree equations you can work on next, see the [proof handoff](proof_handoff.md).

## Unique choice and binary selection

This addresses the converse to
`Unnamed.binary_selection_implies_unique_choice` from the Unpointed registration,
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

The target is typed definitional equality for corrected Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The [corrected-host review](corrected_host/README.md) gives a checked forward translation for universe sorts and identifies the remaining native comparison and structure-projection obligations. Full closure requires every permitted target derivation to be interpreted in the separating model, directly or by translation into a sound judgment. [Sort-rule receipt](corrected_host/receipt.json) · [Corrected replay of 56 fork and tracked-model declarations](corrected_host/fork_replay.json)

For a record with fields `carrier : Type` and `element : carrier`, every derivation in its ten-rule fragment now translates into Lean4Lean's typed equality and is sound on the fork, provided the corresponding input judgments translate and are valid. The second field's type is the first projection of the same record. The fork model also interprets fields at every valid index in a finite telescope of small data families. The reference calculus still needs a declaration rule connecting arbitrary permitted inductive environments to the corrected target. [Record projection review](record_projection/README.md) · [Proof and replay receipt](record_projection/receipt.json)

The corrected declaration judgment now checks a permitted dependency stream from an empty kernel environment. All five published definitions unfold at `Prop` there and translate into typed equalities in one ordered Lean4Lean environment. Their exact bodies match the fork formulas. Excluded middle, weak excluded middle and Boolean comprehension fail at the root. Both unique-choice schemata hold for set-valued diagrams. The proof identifies the remaining premise for using these verdicts to exclude an arbitrary proof term in the host. [Corrected environment and fork verdicts](checked_environment/README.md) · [Verification receipt](checked_environment/receipt.json)

The fork now interprets the dependent recursor for a native family of indexed well-founded trees. The constructor equation holds for arbitrary compatible children, including positions gained at a leaf, and commutes with substitution. The corrected kernel and the ordered Lean4Lean environment agree on the checked equation under its nine binders. [Indexed tree review](indexed_w/README.md) · [Verification receipt](indexed_w/receipt.json)

The tracked interpretation now uses a concrete deterministic program evaluator. With classical predicates, the graph of a diagonal Boolean is total and single-valued but has no tracked selector. Quotient lifting nevertheless reuses the original program of every invariant map, including under context substitution. All five published formulas now have positive and negative fragment-level evaluations across the classical, fork and assembly interpretations. [Tracked quotient and five-principle review](tracked_quotient/README.md) · [Verification receipt](tracked_quotient/receipt.json)

A soundness induction now covers all 13 constructors of the pinned Lean4Lean typed equality, on explicit model and declaration terms. The corrected kernel’s dependent eliminator for `False` has a realized signature. Its addition preserves emptiness through arbitrary checked ordinary declaration streams. The five-formula environment provably omits `Bool.rec`. An ordered extension installs its corrected signature and both constructor equations. Checking a function only on arguments currently at the root fails on the fork when new arguments appear at a leaf. [Typed equality, empty elimination and the fork obstruction](core_soundness/README.md) · [Verification receipt](core_soundness/receipt.json)

The two-leaf fork now interprets the entire reference equality judgment by checking functions on all leaf arguments. Relative to a supplied set universe, the published excluded-middle and weak-excluded-middle propositions are each independent in every checked ordinary extension of the displayed logical environment. The root forces neither formula, while both terminal leaves force each whole formula. That environment realizes the corrected dependent recursors for `False` and `Or`. Both `Or.rec` constructor conversions translate from native expressions whenever their six arguments have typed translations. Transfer for arbitrary corrected-4.33.1 judgments remains open. [Fork soundness and the independence theorems](fork_soundness/README.md) · [Verification receipt](fork_soundness/receipt.json)

The fork also realizes the corrected object `propext` declaration with `Eq`, `Iff`, their dependent recursors and constructor computations. Both independence results persist through checked ordinary extensions of this stronger environment. The forward rules now cover equality K conversion at a variable proof and both raw `Iff` projections. A permitted native quotient extension types `Quot.lift`. The displayed reference environment has no declaration for that constant. [Primitive declarations and conversions](fork_primitives/README.md) · [Verification receipt](fork_primitives/receipt.json)

The fork now realizes all four native quotient primitives and the standard object axiom `Quot.sound`. A root class uses the full representative and its two restrictions. Both `Quot.lift` and `Quot.ind` compute on `Quot.mk`, and their native open computations translate when the arguments have typed translations. Excluded middle and weak excluded middle each remain independent in the reference basis with **both** permitted object axioms and after every checked ordinary extension. The corrected kernel can also install the standard `List` inductive and type `List.rec`. A general bridge must interpret such generated recursors in the corresponding extended reference environment. [Quotient construction and scope](fork_quotients/README.md) · [Verification receipt](fork_quotients/receipt.json)

The corrected dependent list recursor now has a fork interpretation, including both generated constructor rules. Its verified declarations can be combined with any compatible realized reference environment. A fresh-name theorem shows why a name-preserving bridge for arbitrary native streams must vary its reference environment. [List recursion and environment extension](fork_lists/README.md) · [Verification receipt](fork_lists/receipt.json)

A single rule now transports any registered constructor computation to an open typed equality, including dependent arguments after the major premise. The corrected kernel replay exercised seven generated rules. Both list rules and the indexed tree rule also produced typed reference certificates. The nested case identifies a specific missing header in the combined fork basis, `Thicket.rec_1`, and an auxiliary computation whose constructor and recursor have different parameter counts. [Constructor-rule review](constructor_rules/README.md) · [Verification receipt](constructor_rules/receipt.json)

The nested tree review supplies that auxiliary header and typed certificates for all four nested computations. Ordinary list recursion derives both auxiliary equations. Given meanings for the type, both constructors and the main recursor in the set-coded fork, the complete environment is realized exactly when the main recursor's two equations hold. In fork diagrams, simultaneous dependent recursion commutes with restriction at both the tree and the forest. [Nested recursor proofs](nested_recursors/README.md) · [Verification receipt](nested_recursors/receipt.json)

For the two unique-choice schemata, corrected Lean checks an axiom-free description-operator equivalence. Full unique choice is also equivalent to mere existence of dependent sections for pointwise inhabited subsingleton families. Regular-image semantics supplies a unique map for any total single-valued relation. In the tracked example the input projection is both monic and epic. It is the coequalizer of no parallel pair. ConLeche’s one-world function spaces, in turn, contain the selector excluded by the proposed symmetric model. [Selection, truncation and the two model boundaries](internal_selection/README.md) · [Native proof replay from an empty environment](internal_selection/NATIVE_REPLAY.md)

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
The [axiom census](evidence/ChoiceComparison.axioms.txt) is checked after the Unpointed proof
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

The [fork conversion review](fork_conversion_review.md) interprets a type-valued quotient lift at a constructor, proves based equality elimination under substitution, and identifies the existential-image obstruction in the tracked-data interpretation. [Replay receipt](fork_conversion_receipt.json)

The [dependent-product and tracked-image review](product_and_image_review.md) proves the fork product rules, strict data-code substitution, and the failure of Boolean descent for the tracked diagonal projection. [Rule receipt](product_and_image_receipt.json)
