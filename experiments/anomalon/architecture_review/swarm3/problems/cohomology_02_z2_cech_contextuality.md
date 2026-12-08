FAMILY: cohomology
# Stage 5 Problem 2 (DER-14501): Z/2 context-cover Cech cohomology, parity functional duality, and Mermin-Peres / GHZ / Specker obstructions

Freeze this text as `claim_v1` for Stage 5 Problem 2 (`DER-14501` on `R4`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and structures

In `DER-116` (`ContextParityCertificates`) and `DER-52` (`LocalCompatibility`), parity contextuality certificates and 3-window Bool frustration were stated as separate non-assignment theorems. Stage 5 unifies them as nonzero classes in a finite `Z/2` (`Bool` with `xor`) linear / Cech cochain system:

1. **Finite `Z/2` cochain system (`Z2CochainSystem`):**
   - `numVars : Nat`, `numCtxs : Nat`, and an `xor`-linear coboundary map `d0Mod2 : (Fin numVars -> Bool) -> (Fin numCtxs -> Bool)` satisfying `d0Mod2_zero` and `d0Mod2_xor`.
   - `Z2Cohomologous S c1 c2 : Prop := exists x : Fin S.numVars -> Bool, forall j : Fin S.numCtxs, xor (c1 j) (c2 j) = S.d0Mod2 x j`, setoid `z2CohomSetoid S`, quotient `H1Z2 S := Quotient (z2CohomSetoid S)`, `classZ2 S`, `zeroClassZ2 S`, and `addClassZ2 S`.
2. **Dual parity functional:**
   - A context subset mask `mask : Fin S.numCtxs -> Bool` annihilating `im(d0Mod2)` (`forall x, xorFold (fun j => mask j && S.d0Mod2 x j) = false`) defines a well-defined linear functional `H1Z2 S -> Bool` detecting nonzero cohomology classes without brute-force search over `Fin S.numVars -> Bool`.

## Claim CH2

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Gluing criterion and dual parity obstruction:** Establish `glues_iff_class_zero : (exists x, S.d0Mod2 x = target) <-> classZ2 S target = zeroClassZ2 S`, group laws on `H1Z2 S`, descent of coboundary-annihilating parity functionals to `H1Z2 S`, and `parityFunctional_obstruction : parityEval mask target = true -> classZ2 S target != zeroClassZ2 S`.
2. **Mermin-Peres (`9` variables, `6` contexts) and positive control:** Exhibit inhabited local sections on each of the 6 contexts, show `merminPeres_class_nonzero : classZ2 mpSys mpTarget != zeroClassZ2 mpSys` via the all-contexts parity functional, and show `merminPeres_evenControl_class_zero : classZ2 mpSys mpEvenTarget = zeroClassZ2 mpSys` with explicit global valuation matching `mermin_peres_even_control`.
3. **GHZ (`6` variables, `4` contexts) and positive control:** Exhibit inhabited local sections on each of the 4 contexts, bridge `Bool` `xor` targets to `ContextParityCertificates.sgn` products, show `ghz_class_nonzero : classZ2 ghzSys ghzTarget != zeroClassZ2 ghzSys`, and show `ghz_flippedControl_class_zero : classZ2 ghzSys ghzFlippedTarget = zeroClassZ2 ghzSys`.
4. **3-window Specker parity triangle (`DER-52` / `DER-116`) and generic `AllEven` odd-context bridge:** Formulate the 3-variable, 3-window Cech parity cover (`x0 xor x1 = false`, `x1 xor x2 = false`, `x2 xor x0 = true`), show local window and pairwise overlap inhabitation alongside `speckerParity_class_nonzero`, connect parity frustration to `specker_no_global_table`, and show that every `AllEven` odd-context incidence table (`DER-116` Part A) over `Bool` induces a nonzero `Z/2` parity obstruction against the all-`true` context target.

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), compute exact `F_2` Gaussian elimination ranks of `d0Mod2`, `dim H^0 = numVars - rank`, and `dim H^1 = numCtxs - rank` on Mermin-Peres (`9, 6, rank 5, dim H^0 = 4, dim H^1 = 1`), GHZ (`6, 4, rank 3, dim H^0 = 3, dim H^1 = 1`), Specker 3-window (`3, 3, rank 2, dim H^0 = 1, dim H^1 = 1`), 4-cycle (`4, 4, rank 3, dim H^1 = 1`), and open 3-path (`4, 3, rank 3, dim H^1 = 0`), verifying dual parity witnesses and positive controls.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; a `statement500` summary; and one required JSON record block.