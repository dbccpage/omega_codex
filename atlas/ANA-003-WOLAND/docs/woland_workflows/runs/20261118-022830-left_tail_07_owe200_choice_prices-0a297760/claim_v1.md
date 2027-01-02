FAMILY: left_tail
# OWE-200: choice-principle prices, equivariant separation, and the Prop-to-Type boundary on U0

Freeze this text as `claim_v1` for Stage 1 Problem 7 (`OWE-200`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and definitions in Lean 4.33.0 core

Work in Lean 4.33.0 core (`S0_lean_core_host`, zero Mathlib, zero external imports, `#print axioms` within `{propext, Quot.sound}`). Define on `Type` (universe `0`):
- `Ends (X : Type)`: `swap : X -> X`, `invol : forall x, swap (swap x) = x`, `free : forall x, swap x != x`, `oneOrbit : exists a, forall x, x = a \/ x = swap a`; and `U0 := Sigma Ends` (structure with `H : Type` and `ends : Ends H`).
- `BinarySelection : Prop`:
  `forall (I Y : Type) (R : I -> Y -> Prop), (forall i, exists a b : Y, a != b /\ forall y, R i y <-> y = a \/ y = b) -> exists f : I -> Y, forall i, R i (f i)`.
- `U0FamilySection : Prop`:
  `forall (I : Type) (p : I -> U0), Nonempty (forall i : I, (p i).H)`.
- `UniqueChoice : Prop`:
  `forall (X Y : Type) (R : X -> Y -> Prop), (forall x, exists y, R x y) -> (forall x y y', R x y -> R x y' -> y = y') -> exists f : X -> Y, forall x, R x (f x)`.
- `UniqueChoiceBool : Prop`: `UniqueChoice` restricted to `Y = Bool`.
- `WLEM : Prop := forall P : Prop, not P \/ not (not P)`, `DNE : Prop := forall P : Prop, not (not P) -> P`, `EM : Prop := forall P : Prop, P \/ not P`, and `BoolComp : Prop := forall (X : Type) (p : X -> Prop), exists f : X -> Bool, forall x, p x <-> f x = true`.

## Claim LT7

Establish or refute each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`, zero `Classical.choice`):
1. **Exact factorizations of `BinarySelection`, `UniqueChoice`, and `UniqueChoiceBool` on two-element fibres:**
   - Show `BinarySelection -> UniqueChoice -> UniqueChoiceBool`, and show `BinarySelection <-> (UniqueChoice /\ U0FamilySection)` (using `UniqueChoice` to equip any family `F : I -> Type` of propositionally two-element fibres `exists a b : F i, a != b /\ forall x, x = a \/ x = b` with a uniform free involution `swap : forall i, F i -> F i` via the total single-valued off-diagonal relation `x != y`!).
   - Determine whether `UniqueChoiceBool` alone already yields uniform `Bool`-valued equality decision (`exists eqb : (i : I) -> F i -> F i -> Bool, forall i x y, eqb i x y = true <-> x = y`) on every family `F : I -> Type` of propositionally two-element fibres WITHOUT `EM` or `WLEM`!
   - Determine whether `UniqueChoiceBool` or `UniqueChoice` implies `BinarySelection` inside internal `Z/2`-equivariant models (`Z2Set`: carrier `X` with involution `act : X -> X`, `act (act x) = x`, equivariant maps `f (act x) = act (f x)`, and equivariant relations `R (act x) (act y) <-> R x y`): construct an explicit finite `Z2Set` countermodel in Lean core where equivariant `UniqueChoice` and `UniqueChoiceBool` hold on all finite decidable `Z2Set` targets (unique relational witnesses automatically commute with `act`!), whereas equivariant `BinarySelection` and `U0FamilySection` FAIL on the flip torsor `(Bool, Bool.not)` over the trivial one-point `Z2Set` `(Unit, id)`!
   - Also construct an explicit `Z/2`-orbit / quotient-setoid countermodel separating relational totality + uniqueness-up-to-flip (`forall i, exists y, R i y /\ forall y', R i y' -> y' = y \/ y' = flip y`) from invariant `Bool` selector extraction (`exists f : I -> Bool, Equivariant f /\ forall i, R i (f i)`).
2. **Logical and decidability prices on `U0` (`OWE-45`, `OWE-36`, `DER-90`, `DER-802`, `DER-803`):**
   - Show that for a single `p : U0` and `a : p.H`, pointed initiality / `localBill (orient p a)` is equivalent to `Nonempty (DecidableEq p.H)` (`OWE-45` carrier-equality decision price), whereas per-object existence `forall p : U0, exists a : p.H, localBill (orient p a)` is equivalent to `UniqueChoiceBool`, and family-indexed pointed orientation `forall (I : Type) (p : I -> U0), exists pick : (i : I) -> (p i).H, forall i, localBill (orient (p i) (pick i))` (or `exists read : (i : I) -> (p i).H -> Bool, ...`) is equivalent to `BinarySelection`!
   - Connect `WLEM`, `DNE`, `EM`, and `BoolComp` cleanly into a single Lean core implication/equivalence lattice with `BinarySelection`, `UniqueChoice`, and `UniqueChoiceBool` (including `BoolComp <-> EM /\ UniqueChoiceBool`, observer cotransitivity `<-> WLEM`, observer zero-stability `<-> DNE`, and whether `EM + UniqueChoiceBool` implies `BinarySelection`? Check carefully: does `EM + UniqueChoiceBool` imply `BinarySelection` on general `Y : Type`, or does `EM + UniqueChoice` fail to imply `BinarySelection` in `Z2Set` because `Z2Set` over classical `Bool` satisfies equivariant `UniqueChoice` while failing equivariant `BinarySelection`!).

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), exhaustively enumerate over `Z/2`-sets of size `n in 1..=4` (involutions on `{0, ..., n - 1}`):
- all `Z/2`-equivariant binary relations `R` from `I` (`|I| in 1..=2`) to `Y` (`|Y| in 2..=4`),
- verify that **100%** of equivariant total single-valued relations `R` admit a unique equivariant function `f : I -> Y` (`0` counterexamples to equivariant `UniqueChoice`),
- count the exact number of equivariant unordered-two-fibre relations `R` that admit `0` equivariant selectors `f : I -> Y` (confirming the minimal obstruction at `|I| = 1` trivial action, `|Y| = 2` swap action).

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; explicit `OWE-200` status audit (what is settled in Lean core vs equivariant internal separation vs external host metatheory); a `statement500` summary; and one required JSON record block.
