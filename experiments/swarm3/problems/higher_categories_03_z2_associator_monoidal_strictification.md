FAMILY: higher_categories
# Stage 4 Problem 3 (DER-14402 / DER-206): Bool-graded monoidal presentation family over xorPres, Mac Lane pentagon and triangle laws, and readout-changing strictification obstruction

Freeze this text as `claim_v1` for Stage 4 Problem 3 (`DER-14402` on `R6`, bridging Stage 4 higher categories to `DER-206` `Z2Associator`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and comparison classes

On bare ungraded presentations `(Pres, WPath, WPath2)`, every associator and unitor can be chosen strictly (`DER-14400`). Stage 4 Problem 3 tests whether strictness survives when presentations are graded by a monoidal binary operation (`Bool` with `xor` tensor and unit grade `false`), each grade `x : Bool` carries `xorPres := ⟨Bool, Bool, xorObs⟩`, and rebracketing `(x ^^ y) ^^ z -> x ^^ (y ^^ z)` is witnessed by a presentation 1-path `alpha x y z : WPath xorPres xorPres`:

1. **Automorphism group parameterization on `xorPres`:** Define `isoOfBit : Bool -> WPath xorPres xorPres` by `isoOfBit false := idPath xorPres` and `isoOfBit true := xorNegPath`, and `bitOfIso (K : WPath xorPres xorPres) : Bool := K.car.fwd false`. For any three-table `a : Z2Associator.T3`, define `isoAssociator a x y z := isoOfBit (a x y z)`, alongside `strictAssociator _ _ _ := idPath xorPres` and `xyzAssociator := isoAssociator Z2Associator.xyz`.
2. **Mac Lane pentagon, normalized triangle, monoidal rebracketing, and parity readout:**
   - `PentagonXor alpha`: for all `w x y z : Bool`, `compPath (alpha (w ^^ x) y z) (alpha w x (y ^^ z)) = compPath (alpha x y z) (compPath (alpha w (x ^^ y) z) (alpha w x y))` (or witnessed by `WPath2`, equivalent by `wpath2_nonempty_iff_eq`).
   - `TriangleXor alpha`: normalized middle-unit law `forall x z : Bool, alpha x false z = idPath xorPres` (matching Mac Lane's triangle with trivial left and right unitors `idPath xorPres`).
   - `rebracketAssociator (g : Bool -> Bool -> WPath xorPres xorPres) alpha x y z`: conjugates `alpha x y z` by tensor-comparison 1-paths `g y z`, `g (x ^^ y) z`, `g x (y ^^ z)`, and `g x y`, defining monoidal equivalence `MonoidalEquiv alpha beta` (and `Strictifiable alpha := MonoidalEquiv alpha strictAssociator`).
   - Concrete carrier-action readout `monoidalParityReadout alpha : Bool := xor ((alpha true true true).car.fwd false) ((alpha true false true).car.fwd false)`.

## Claim HC3

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Exhaustive automorphism group isomorphism `(Bool, xor) <-> (WPath xorPres xorPres, compPath)`:** Show `isoOfBit_false`, `isoOfBit_xor : isoOfBit (u ^^ v) = compPath (isoOfBit u) (isoOfBit v)`, `isoOfBit_inv : invPath (isoOfBit u) = isoOfBit u`, `bitOfIso_isoOfBit : bitOfIso (isoOfBit u) = u`, `isoOfBit_injective`, and `every_wpath_xorPres_eq_isoOfBit : forall K : WPath xorPres xorPres, K = isoOfBit (bitOfIso K)` (hence every associator `alpha : Bool -> Bool -> Bool -> WPath xorPres xorPres` equals `isoAssociator (fun x y z => bitOfIso (alpha x y z))`).
2. **Pentagon and triangle correspondence with `DER-206` (`Z2Associator`):** Show:
   - `pentagonXor_isoAssociator_iff : PentagonXor (isoAssociator a) <-> Z2Associator.Coherent a` (and in `WPath2` form via `wpath2_nonempty_iff_eq`),
   - `triangleXor_isoAssociator_iff : TriangleXor (isoAssociator a) <-> forall x z : Bool, a x false z = false`,
   - `xyzAssociator_pentagon_and_triangle : PentagonXor xyzAssociator /\ TriangleXor xyzAssociator` (since `Z2Associator.xyz x false z = (x && false && z) = false` and `Z2Associator.xyz_coherent`).
3. **Coboundary equivalence and readout-changing strictification obstruction:** Show that rebracketing `isoAssociator a` by `g : Bool -> Bool -> WPath xorPres xorPres` yields `isoAssociator (fun x y z => xor (a x y z) (Z2Associator.cob (fun x y => bitOfIso (g x y)) x y z))`, so `Strictifiable (isoAssociator a) <-> Z2Associator.IsCoboundary a`. Establish:
   - `monoidalParityReadout strictAssociator = false`,
   - `monoidalParityReadout_rebracket_eq`: `monoidalParityReadout` is invariant under every monoidal rebracketing `g`,
   - `monoidalParityReadout xyzAssociator = true`,
   - `xyzAssociator_not_strictifiable : not (Strictifiable xyzAssociator)`, and
   - `strictification_must_change_readout`: any coherent associator `beta` that is `Strictifiable beta` satisfies `monoidalParityReadout beta != monoidalParityReadout xyzAssociator`, so replacing `xyzAssociator` by any strictifiable monoidal presentation family alters `monoidalParityReadout`.

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), exhaustively enumerate all `256` `WPath xorPres xorPres`-valued associators `alpha : Bool^3 -> Aut(xorPres)` and all `16` monoidal rebracketings `g : Bool^2 -> Aut(xorPres)`, recording exact counts for `PentagonXor` (`16` coherent associators: `8` coboundaries with `monoidalParityReadout = false` and `8` in the `xyzAssociator` class with `monoidalParityReadout = true`), `TriangleXor` (`64` normalized associators), and `PentagonXor /\ TriangleXor` (`4` normalized coherent associators: `2` strictifiable coboundaries and `2` non-strictifiable in the `xyzAssociator` class), verifying readout invariance across all `256 * 16 = 4,096` rebracketing pairs.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; a `statement500` summary; and one required JSON record block.
