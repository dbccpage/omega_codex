# Mathematics

Every symbol used in a finite claim is defined here. The original sentences stay in `../original/`. A narrowed statement says so in `claims.md`.

## Carriers and relations

`Fin 2` is the Lean type of natural numbers strictly less than 2. Its elements are `0` and `1`. `fin2ZeroNeOne` is the theorem `(0 : Fin 2) ≠ 1`, obtained from `Nat.zero_ne_one` by looking at the underlying values. This inequality is part of the supplied type. It is not derived from a glyph.

`Unit` is the Lean type with one element, written `()`.

`Irrefl r` means `∀ x, ¬ r x x`.

`Pair x y` means `x = 0 ∧ y = 1`, for `x y : Fin 2`.

`Push r c x y` means `∃ a b, r a b ∧ c a = x ∧ c b = y`.

`collapse` is the constant function `Fin 2 → Unit`.

`Sym x y` means `Pair x y ∨ Pair y x`.

`SelfLoop x y` and `LoopOnly x y` both mean `x = 0 ∧ y = 0`. They are the same relation, named twice because one claim is about symmetry and the other is about exclusion.

`Role` is an inductive type with two constructors, `payer` and `payee`, and no equations between them.

`Pole` is a structure with fields `incidence : Fin 2` and `side : Fin 2`.

`filler p` is `p`. Sameness of fillers in this model is equality of poles.

## Propositional skeleton

`P1`, `P2`, `P3`, `P4`, `C`, and `D` are propositional variables.

The three bridges are the implications `P1 ∧ P2 → C`, `C ∧ P3 → D`, and `D ∧ P4 → False`.

They are hypotheses of the bookkeeping theorems. They are not proved from any reading of "witness".

In the Rust check the same letters range over the two Boolean values, and `→` is the material conditional. The survey has `2^6 = 64` assignments.

## Reciprocal loop

`A` and `B` are propositional variables. A reciprocal loop here means `A → B` and `B → A`. Separation would be the failure of `A ↔ B`. The theorem `reciprocalLoopNeedNotSeparate` shows a case where the loop holds and `A ↔ B` also holds.

## Narrowed readings of the original wording

The note's "5-atom exhibit" is an inventory of five supplied items: the two elements of `Fin 2`, the relation `Pair`, the instance `(0, 1)`, and the law `Irrefl`. The obstruction is `identifyingEndpointsMakesALoop`. The number 5 is that inventory. It is not a theorem that every mark has five parts.

The note's sentence that forgetting order returns to one blob is read as: `Sym` is irreflexive only by collapsing `0` with `1`. `forgettingOrderIsNotOneBlob` denies that reading. A weaker sentence, "forgetting order discards orientation," is true of this example and is not the sentence that was checked.

"Reciprocity alone permits collapse" is read as: there exists a relation on `Fin 2` such that relatedness implies the swapped relatedness, and the relation is not irreflexive. That is `reciprocityPermitsALoop`.

"Distinct roles can share an occupant" is read as: `payer ≠ payee`, and the unique function `Role → Unit` identifies the two values. That is `twoRolesOneOccupant`.

"A nonempty exclusion need not be anti-co-occupancy" is read as: some ordered pair fails `LoopOnly`, and `LoopOnly` is not irreflexive. That is `exclusionDoesNotYieldIrrefl`.

"Local nonidentity does not entail a global count of two" is read as: the four poles above are pairwise unequal, the two sides of each incidence are unequal, and poles with different incidence indices are unequal. That is `fourPolesStayDistinct` together with `localSidesDiffer` and `distinctIncidencesDiffer`. The model does not define a cross-incidence relation other than equality of poles, which never holds across incidences.

"The conditional set is minimal under deletion" is read inside the skeleton only. The four premises with the three bridges prove `False`. Each subset that drops exactly one premise has a satisfying assignment of the six variables. Any smaller subset of a satisfiable three-premise set is satisfiable, so no proper subset of the four is unsatisfiable under those bridges. This is deletion-minimality for that skeleton. It is not a claim about a minimum ontology. The original uses that phrase, and the original is right to limit it.

## Terms

A result on this page holds on the terms named in its statement: the carrier, the relation, and the bridges when they are hypotheses. The link that supplies those terms is the theorem's binder list. Nothing in these statements is a term about primitive witness. The DAG nodes that still say "admission" are cited by their existing names in `evidence.md`.
