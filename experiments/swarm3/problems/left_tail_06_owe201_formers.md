FAMILY: left_tail
# OWE-201: one-point closure across type formers vs two-ness entry boundaries

Freeze this text as `claim_v1` for Stage 1 Problem 6 (`OWE-201`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and comparison class `C_formers`

`OWE-201` asks how far the `AtMostOne` closure of `DER-401` (`TwonessSupply.lean`) and `DER-12100` (`FormerClosure.lean`) extends across Lean 4.33.0 core (`S0_lean_core_host`) type formers, and exactly where `Two A` (`exists x y : A, x != y`, equivalently an injective `Bool -> A`) can enter.

Define `AtMostOne (A : Type) : Prop := forall x y : A, x = y` and `Two (A : Type) : Prop := exists x y : A, x != y`.

Consider the universe-0 / universe-1 former grammar `OneClosed : Type -> Prop` generated from zero-point and one-point base types (`Empty`, `PEmpty`, `Unit`, `PUnit`, `PLift P` for any `P : Prop`, `ULift A`) and closed under:
- binary products `Prod A B` and `PProd A B`,
- dependent pairs `Sigma B` and `PSigma B` when index `A` and every fibre `B a` lie in `OneClosed`,
- dependent functions `forall a : A, B a` for arbitrary index `A : Type` when every fibre `B a` lies in `OneClosed`,
- subtypes `{ a : A // p a }` for arbitrary `p : A -> Prop` when `A` lies in `OneClosed`,
- quotients `Quot r` and `Quotient s` for arbitrary `r` / setoid `s` when `A` lies in `OneClosed`,
- single-constructor recursive trees `W A B` when shape `A` lies in `OneClosed`,
- single-field wrapper inductives / retracts (`exists f : A -> B, forall b, exists a, f a = b`) when `A` lies in `OneClosed`.

Contrast `OneClosed` with the two-ness entry formers in `S0_lean_core_host`:
- binary coproduct `Sum Unit Unit` (`Unit + Unit`),
- option / two-constructor inductives (`Bool`, `Option Unit`),
- proposition sort `Prop` as a value carrier (`False != True`),
- universe-1 type pair `{ X : Type // X = Unit \/ X = Empty }` (`Unit != Empty`),
- explicit off-diagonal pair supply `S1_off_diagonal_pair_witness` (`exists x y : A, x != y`) or `U0_free_single_orbit` (`Ends A`).

## Claim LT6

Establish or refute each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Full closure of `OneClosed`:** Every `A : Type` in `OneClosed` satisfies `AtMostOne A`, admits zero irreflexive related pairs, admits zero injective maps `Bool -> A`, and admits zero `Ends A` structures.
2. **Exact two-ness entry equivalence in `Type`:** For every `A : Type`, the following five conditions are equivalent in Lean core with zero choice:
   - `Two A` (`exists x y : A, x != y`),
   - `exists e : Bool -> A, forall b1 b2, e b1 = e b2 -> b1 = b2`,
   - `exists e : Sum Unit Unit -> A, forall u1 u2, e u1 = e u2 -> u1 = u2`,
   - `exists r : A -> A -> Prop, (forall x, not (r x x)) /\ exists x y, r x y`,
   - `exists B : Type, exists f : B -> A, not (AtMostOne (Subtype (fun a => exists b, f b = a)))`.
3. **Sharpness of side conditions and boundary separation:** Dropping `OneClosed` on the `Sigma` index, `Pi` codomain fibre, or `W`-type shape sort immediately admits `Bool`-sized carriers (`Two`), and none of `Bool`, `Sum Unit Unit`, `Option Unit`, or `Prop` lies in `OneClosed`. State explicitly what `OneClosed` covers in `S0_lean_core_host` and why a metatheoretic induction over all open Lean 4 environment declarations remains a host-metatheory statement outside internal `Type` reflection (`OWE-201` narrowed vs remaining metatheoretic part).

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), implement an exact finite cardinality evaluator for bounded former ASTs of depth `<= 3` (`Empty=0`, `Unit=1`, `Prod`, `Sigma`, `Pi` over domain sizes `0..=2`, `Subtype` subsets, `Quot` partitions, vs `Sum`, `Option`, `Bool=2`), verifying across all generated ASTs that `OneClosed` ASTs evaluate exclusively to `{0, 1}` whereas every AST reaching cardinality `>= 2` uses at least one two-ness entry former (`Sum`, `Option`, `Bool`, or `PairWitness`).

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; explicit `OWE-201` scope split (internal former-grammar theorem vs external Lean 4 environment metatheory); a `statement500` summary; and one required JSON record block.
