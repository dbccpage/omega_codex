FAMILY: identity
# Stage 3 Problem 1 (DER-14300 / OWE-30): Witnessed presentation 1-paths, 2-path homotopies, interchange, and 0-truncation of path spaces

Freeze this text as `claim_v1` for Stage 3 Problem 1 (`DER-14300`, retiring `presentation_record_equality_terms` on `OWE-30` as `DISCHARGED_BY DER-14300`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and structures

Recall from `DER-130` and `DER-700`/`DER-701` bundled presentations `Pres` (`X : Type`, `R : Type`, `obs : DiffObs X R`), explicit two-sided bijections `Bij A B` (`fwd`, `bwd`, `fwd_bwd`, `bwd_fwd`), and presentation isomorphisms `PresIso P Q` (`car : Bij X X'`, `res : Bij R R'`, `delta_transport`, `zero_transport`).

1. Define the **witnessed 1-path type** between bundled presentations:
   `WPath (A B : Pres) : Type := PresIso A.obs B.obs`
   with identity `idPath A := PresIso.refl A.obs`, inverse `invPath K := K.symm`, and composition `compPath K L := K.trans L`.
2. Define the **witnessed 2-path record** between parallel 1-paths `K L : WPath A B`:
   `WPath2 (K L : WPath A B) : Type` with fields:
   - `car_htpy : forall x : A.X, K.car.fwd x = L.car.fwd x`
   - `res_htpy : forall r : A.R, K.res.fwd r = L.res.fwd r`

## Claim I1

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Derived backward homotopies:** From any `alpha : WPath2 K L`, derive `bwd_car_htpy : forall y : B.X, K.car.bwd y = L.car.bwd y` and `bwd_res_htpy : forall s : B.R, K.res.bwd s = L.res.bwd s` without additional fields in `WPath2`.
2. **Vertical 2-path groupoid structure:** Define `refl2`, `symm2`, and `trans2` on `WPath2`, and establish vertical unit (`refl2_trans2`, `trans2_refl2`), inverse (`trans2_symm2`, `symm2_trans2`), involution (`symm2_symm2`), and associativity (`trans2_assoc`) laws.
3. **Horizontal composition, whiskering, and interchange:** Define horizontal composition `hcomp2` and left/right whiskering `whiskerL`, `whiskerR` of 2-paths across `compPath`, establish compatibility of whiskering with `hcomp2`, and establish the 2-groupoid **interchange law**:
   `trans2 (hcomp2 alpha1 beta1) (hcomp2 alpha2 beta2) = hcomp2 (trans2 alpha1 alpha2) (trans2 beta1 beta2)`.
4. **1-path laws as both 2-paths and record equalities, plus `Bij (WPath2 K L) (K = L)`:** Construct explicit 1-path associativity, left/right unit, and left/right inverse witnesses in `WPath2`, and construct an explicit two-sided bijection `Bij (WPath2 K L) (K = L)` via `PresIso.ext`. Conclude that each path space `WPath A B` is 0-truncated (`forall p q : WPath2 K L, p = q`), whereas `Pres` itself has distinct parallel 1-paths (`xorPres` `idPath` vs `negIso` and `offImagePres` `idPath` vs `offImageSwap`, where `offImageSwap` shares `mapPair` with `idPath` yet admits no `WPath2` to `idPath`).

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), replay 1-path composition/inversion/identity and 2-path vertical/horizontal whiskering and interchange across finite isomorphism chains on `xor_obs` (`n = 2, m = 2`) and `off_image_obs` (`n = 1, m = 4`), verifying `WPath2` collapse to record equality alongside negative controls where distinct parallel 1-paths have empty `WPath2`.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; explicit retirement confirmation for `OWE-30`; a `statement500` summary; and one required JSON record block.
