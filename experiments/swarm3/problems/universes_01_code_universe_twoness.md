FAMILY: universes
# Stage 2 Problem 1 (DER-14200 / OWE-201): Reflected Tarski-style code universe, former equivalences, and internal floor-free one-point closure

Freeze this text as `claim_v1` for Stage 2 Problem 1 (`DER-14200`, addressing `OWE-201` on `U`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and comparison class `C_code_universe`

`DER-401`, `DER-12100`, and `DER-14101` establish `AtMostOne` closure via external predicates (`Formed X : Type -> Prop`, `OneClosed : Type -> Prop`) over `Type`. `OWE-201` notes that an external predicate on `Type` is not yet an inductive Tarski-style universe of syntactic codes `U : Type` with decoding `El : U -> Type` inside Lean 4.33.0 core.

Fix a floor parameter `F : Type` and consider an inductive universe of codes `U (F : Type) : Type 1` (or small code grammar when indices/predicates/relations are coded internally or over small carriers) together with decoding `El : U F -> Type` closed under:
1. `empty` (decoding to `Empty`),
2. `unit` (decoding to `Unit`),
3. `floor` (decoding to the supplied floor carrier `F`),
4. `sigma (a : U F) (b : El a -> U F)` (decoding to `Sigma (fun x => El (b x))`),
5. `pi (a : U F) (b : El a -> U F)` (decoding to `forall x : El a, El (b x)`),
6. `subtype (a : U F) (p : El a -> Prop)` (decoding to `{ x : El a // p x }`),
7. `quot (a : U F) (r : El a -> El a -> Prop)` (decoding to `Quot r`),
8. `wType (a : U F) (b : El a -> U F)` (decoding to well-founded trees `WTree (El a) (fun x => El (b x))`).

Define a two-sided constructive equivalence record `CodeEquiv (A B : Type)` with fields `toFun : A -> B`, `invFun : B -> A`, `left_inv : forall x, invFun (toFun x) = x`, and `right_inv : forall y, toFun (invFun y) = y`.
Define an internal syntactic predicate `NoFloor : U F -> Prop` (holding recursively on `empty`, `unit`, `sigma`, `pi` codomains, `subtype`, `quot`, and `wType` shapes while excluding `floor`), `AtMostOne (A : Type) : Prop := forall x y : A, x = y`, and `Two (A : Type) : Prop := exists x y : A, x != y`.

## Claim U1

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Universe closure and explicit former equivalences:** Construct `U` and `El` (with derived `prod` and `arrow` codes from `sigma` and `pi`) and exhibit explicit `CodeEquiv` witnesses between `El c` and the corresponding Lean core carrier for `empty`, `unit`, `floor`, `prod`, `arrow`, `sigma`, `pi`, `subtype`, `quot`, and `wType`.
2. **Internal floor-free `AtMostOne` theorem:** Show by structural induction on `c : U F` that `NoFloor c -> AtMostOne (El c)`, and also that `AtMostOne F -> forall c : U F, AtMostOne (El c)` (so when `F` has at most one point, the entire universe `U F` decodes exclusively to carriers with at most one point, admitting zero injective `Bool -> El c` maps).
3. **Exact two-ness entry at `floor`:** Show that `Two (El (.floor : U F)) <-> Two F` (and when `F` carries a two-end `Ends F` structure or `Bool`, `Two (El (.floor : U F))` holds, enabling `Two` on `sigma` over `floor`, `pi` into `floor`, and `wType` with `floor` shapes), turning "which code former creates two-ness inside `U F`" into an internal theorem on `U F` while explicitly stating what remains outside `U F` in `OWE-201` (arbitrary multi-constructor inductive declarations in the open Lean environment).

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), implement an exact finite cardinality evaluator for closed code ASTs in `U(F)` up to depth 3 across floor sizes `|F| in {0, 1, 2}` (covering `Empty`, `Unit`, `Floor`, `Prod`, `Arrow`, `Sigma`, `Pi`, `Subtype` bitmasks, `Quot` equivalence partitions, and bounded-arity `W` trees where empty-arity shapes give finite leaves and positive-arity-only shapes give 0), checking that:
- every `NoFloor` code evaluates to cardinality `<= 1` even when `|F| = 2`,
- when `|F| <= 1`, every code in `U(F)` evaluates to cardinality `<= 1`,
- when `|F| = 2`, `Floor` has cardinality `2` and codes using `Floor` reach cardinalities `>= 2` (including `2, 3, 4`).

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; explicit `OWE-201` scope split (`U F` internal reflection vs open host environment); a `statement500` summary; and one required JSON record block.
