FAMILY: higher_categories
# Stage 4 Problem 1 (DER-14400): Coherent 2-groupoids, whiskering, interchange, Eckmann-Hilton on 2-loops, and strictness on ungraded presentations

Freeze this text as `claim_v1` for Stage 4 Problem 1 (`DER-14400` on `R6`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and structures

In `DER-14300`, bundled presentations `Pres`, witnessed 1-paths `WPath A B := PresIso A.obs B.obs`, and 2-paths `WPath2 K L` satisfy vertical and horizontal composition laws with 0-truncated 1-path spaces (`wpath2_subsingleton`). To separate coherence laws that hold for general non-0-truncated 2-cells from those collapsing by 0-truncation on ungraded presentations, package a general coherent 2-groupoid (`Coherent2Groupoid`, bigroupoid presentation):

1. **Cells and operations:** `Obj`, `Hom1 : Obj -> Obj -> Type _`, `Hom2 : Hom1 a b -> Hom1 a b -> Type _`, `id1`, `comp1`, `inv1`, `id2`, `vcomp`, `vinv`, `hcomp`, with derived left/right whiskering `whiskerL f beta := hcomp (id2 f) beta` and `whiskerR alpha g := hcomp alpha (id2 g)`.
2. **Coherence 2-cells and laws:**
   - Vertical groupoid laws (`vcomp_id2_left`, `vcomp_id2_right`, `vcomp_assoc`, `vcomp_vinv_right`, `vcomp_vinv_left`).
   - Horizontal functoriality (`hcomp_id2`, `interchange : vcomp (hcomp alpha1 beta1) (hcomp alpha2 beta2) = hcomp (vcomp alpha1 alpha2) (vcomp beta1 beta2)`).
   - Coherence 2-isomorphisms `assoc f g h : Hom2 (comp1 (comp1 f g) h) (comp1 f (comp1 g h))`, `lunitor f : Hom2 (comp1 (id1 a) f) f`, `runitor f : Hom2 (comp1 f (id1 b)) f` (with vertical inverses), naturality of `lunitor` and `runitor` with respect to 2-cells, agreement `lunitor_id1_eq_runitor_id1 : lunitor (id1 a) = runitor (id1 a)`, Mac Lane **pentagon** for four composable 1-cells, and Mac Lane **triangle** relating `assoc f (id1 b) g`, `runitor f`, and `lunitor g`.

## Claim HC1

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Whiskering exchange and general Eckmann-Hilton on 2-loops:** For any `G : Coherent2Groupoid`, derive whiskering decomposition (`hcomp alpha beta = vcomp (whiskerR alpha g1) (whiskerL f2 beta) = vcomp (whiskerL f1 beta) (whiskerR alpha g2)`) from `interchange` and vertical unit laws, and for any two 2-loops `alpha beta : G.Hom2 (G.id1 a) (G.id1 a)` at an identity 1-cell `G.id1 a`, conjugate by `lunitor (id1 a) = runitor (id1 a)` using unitor naturality to establish:
   - `eckmann_hilton_hcomp_eq_vcomp`: `vcomp (vinv (lunitor (id1 a))) (vcomp alpha (lunitor (id1 a)))` identifies horizontal and vertical composition so `hcomp alpha beta` conjugated by `lunitor (id1 a)` equals `vcomp alpha beta` and `vcomp beta alpha`, and when `comp1 (id1 a) (id1 a) = id1 a` with trivial unitor (or in conjugated loop space), `hcomp alpha beta = vcomp alpha beta`,
   - `eckmann_hilton_vcomp_comm : G.vcomp alpha beta = G.vcomp beta alpha`,
   - `eckmann_hilton_hcomp_comm : G.hcomp alpha beta = G.hcomp beta alpha`.
2. **Non-0-truncated `Int` 2-loop witness (`int2Groupoid`):** Instantiate `Coherent2Groupoid` on `Obj := Unit`, `Hom1 _ _ := Unit`, `Hom2 _ _ := Int` with `id2 _ := 0`, `vcomp := Int.add`, `vinv := Int.neg`, `hcomp := Int.add`, and strict `assoc`/`lunitor`/`runitor := 0`. Show that `int2Groupoid` has distinct parallel 2-loops (`(1 : Int) != (0 : Int)`), so Eckmann-Hilton holds non-vacuously without 2-cell proof irrelevance.
3. **Strict coherent 2-groupoid on ungraded presentations (`pres2Groupoid`):** Instantiate `Coherent2Groupoid` on `(Pres, WPath, WPath2)` using `idPath`, `compPath`, `invPath`, `refl2`, `trans2`, `symm2`, `hcomp2`, and strict `refl2` associators and unitors (along `PresIso` record equalities `compPath_assoc`, `idPath_comp`, `compPath_id` or `compPath_assoc2`, `idPath_comp2`, `compPath_id2`), establishing Mac Lane pentagon, Mac Lane triangle, unitor naturality, and Eckmann-Hilton across all bundled presentations. Conclude that for bare ungraded presentations, strict 2-groupoid coherence suffices with zero non-trivial 3-cocycle obstruction.

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), replay whiskering, horizontal-vertical interchange, Mac Lane pentagon, Mac Lane triangle, and Eckmann-Hilton loop commutativity both on bounded integer 2-loops `[-3, 3]` in `int2Groupoid` (`49` loop pairs, `2,401` interchange quadruples) and on composable finite `PresIso` chains over `(2, 2)` and `(2, 3)`, alongside a negative control showing non-abelian 2-cell operations violate `interchange`.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; a `statement500` summary; and one required JSON record block.
