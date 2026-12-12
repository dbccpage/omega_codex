FAMILY: relativity
# Stage 7 Problem 2 (DER-14701): Nonabelian frame-graph curvature vs abelian shadows retiring OWE-10707 as NEEDED

Freeze this text as `claim_v1` for Stage 7 Problem 2 (`DER-14701` on `B-GEO`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and structures

Stage 7 connects `DER-12703` (`RulerTransport`), `FiniteGravityObstructions` (`foldTurn4`), and Stage 5 integer graph cohomology (`DER-14500`, `GraphTallyCohomology`) to formalize nonabelian connection holonomy on finite directed graphs, separate commutator curvature from every abelian `Int` or `Z/2` cohomological shadow, and price `ruler_presentation_terms` (`OWE-10707` on `B-GEO`):

1. **Nonabelian `FrameGraph` connection and vertex gauge:**
   - Equip `G : Graph n m` with fiber bijections `stepBij : Fin m -> Bij X X`, walk transport `walkBij`, local vertex gauge `FrameGauge n X := Fin n -> Bij X X`, and gauge-transformed connection `gaugeTransform F g e := (g (G.src e)).symm.trans ((F.stepBij e).trans (g (G.tgt e)))`.
2. **Abelian shadows into `Int` and `Bool` (`Z/2`):**
   - Any homomorphism `shadow : Bij X X -> Int` (`shadow (K.trans L) = shadow K + shadow L`) or mod-2 parity homomorphism `shadowMod2 : Bij X X -> Bool` (`shadowMod2 (K.trans L) = xor (shadowMod2 K) (shadowMod2 L)`) induces a 1-cochain on `G` and evaluates closed-walk holonomies.
3. **Commutator plaquettes and `OWE-10707` shared-end relabelling necessity:**
   - Compare commutator holonomy `commutatorBij K L := K.trans (L.trans (K.symm.trans L.symm))` on `Fin 5` (`swap01` with non-affine `z5WitnessBij` `[0, 2, 1, 3, 4]`, giving even 3-cycle `(0 1 2)` in `[S_5, S_5] = A_5`) and on `V4 = Int^4` (`foldTurn4 e4_0 e4_1` with `foldTurn4 e4_0 e4_2`), plus independent source/target relabelling `(sigma_src, sigma_tgt)` erasing `z5Witness`.

## Claim REL2

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Nonabelian walk holonomy, basepoint gauge conjugacy, and rooted flatness:** Establish `walkBij_append`, `walkBij_reverse`, `walkBij_gauge_covariant` (showing closed-loop holonomy at basepoint `u` conjugates by `g u`), and `flat_iff_closed_loops_id` on any rooted graph where root `r` reaches every vertex.
2. **Vanishing of every abelian shadow on commutator curvature:** Establish `abelianShadow_vanishes_on_commutator` (`shadow (commutatorBij K L) = 0`) and `abelianShadowMod2_vanishes_on_commutator` (`shadowMod2 (commutatorBij K L) = false`), together with `commutator_plaquette_h1_zero` showing the abelianized link-tally cochain of a two-generator commutator loop `[e0, e1]` (`+1, +1, -1, -1`) represents `zeroClass` in Stage 5 `H1Class`.
3. **Two explicit nonzero-curvature commutator plaquettes with zero abelian shadow, plus `OWE-10707` necessity:**
   - On `Fin 5`, construct `swap01Bij` (affine) and `z5WitnessBij` (`[0, 2, 1, 3, 4]`, non-affine witness of `DER-12703`), showing `commutatorBij swap01Bij z5WitnessBij` sends `0 |-> 1 |-> 2 |-> 0` (nontrivial 3-cycle in `A_5`, invisible to EVERY `Int` and `Z/2` homomorphism!).
   - On `V4`, construct `fold01Bij` (`foldTurn4 e4_0 e4_1`) and `fold02Bij` (`foldTurn4 e4_0 e4_2`), showing `commutatorBij fold01Bij fold02Bij` moves `e4_1` nontrivially while its signed traversal tally has `H1Class = zeroClass`.
   - Establish `independent_end_relabel_trivializes_z5Witness` showing that relaxing `OWE-10707` from shared relabelling `c (sigma x) (sigma u)` to independent `(sigma_src, sigma_tgt)` carries the non-affine witness cost `k * x * z5Witness(u)` back to standard identity-transport bilinear cost `k * x * u` (`OWE-10707` -> `NEEDED DER-14701`).

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), run the exact `14,400`-pair census over `S_5 x S_5` (`120 x 120 = 14,400` ordered pairs), counting commuting pairs, non-commuting pairs, confirming all `14,400` commutators land in `A_5` (`60` even permutations, sign parity `0`) so every abelian shadow on `S_5` vanishes on all `13,200` nonzero commutators, alongside the exact `24 x 24 = 576` pair census of orthogonal `foldTurn4` generators on `unitAxes4` and the `Z/5` shared-vs-independent relabelling double-coset check.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; a `statement500` summary; and one required JSON record block.
