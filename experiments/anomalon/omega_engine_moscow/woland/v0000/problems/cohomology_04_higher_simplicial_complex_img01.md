FAMILY: cohomology
# Stage 5 Problem 4 (DER-14503 / IMG-01 slice 1): Degree-generic alternating simplicial cochain complex d_{k+1} o d_k = 0 for all k and bridges to DER-13003, DER-55, and DER-206

Freeze this text as `claim_v1` for Stage 5 Problem 4 (`DER-14503` on `B-GEO`, first derived slice motivating `IMG-01`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and structures

`IMG-01` (`higher_simplicial_carrier_terms` on `B-GEO`) calls for arbitrary degree-`k` simplicial cochain complexes (`k >= 5`) extending the fixed low-degree `Delta^2`, `Delta^3`, `dDelta^3`, and `Delta^4` complexes in `DER-30` and `DER-55` (`HigherSimplicialCohomology`). Stage 5 delivers the constructive degree-generic alternating simplicial cochain complex over any vertex type `V : Type` for all `k : Nat`:

1. **Simplicial face deletion and commuting face law:**
   - `deleteSlot {V : Type} {k : Nat} (i : Fin (k + 2)) (sigma : Fin (k + 2) -> V) : Fin (k + 1) -> V` skipping index `i` (`idx < i` maps to `idx`, `idx >= i` maps to `idx + 1`).
   - Simplicial face identity `deleteSlot_comm` relating double deletions across all ordered pairs `(j, i)` (`j : Fin (k + 2)`, `i : Fin (k + 3)`).
2. **Degree-generic integer cochains and coboundary (`k : Nat`):**
   - `SCochain (V : Type) (k : Nat) := (Fin (k + 1) -> V) -> Int`, sign `altSign (i : Nat) : Int := if i % 2 == 0 then 1 else -1`, and `sCoboundary {V : Type} (k : Nat) (c : SCochain V k) : SCochain V (k + 1)` summing `altSign i.val * c (deleteSlot i sigma)` over `i : Fin (k + 2)`.

## Claim CH4

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Simplicial face identity and `d_{k+1} o d_k = 0` for all `k : Nat`:** Establish `deleteSlot_comm` and `sCoboundary_comp_zero : forall {V : Type} (k : Nat) (c : SCochain V k) (sigma : Fin (k + 3) -> V), sCoboundary (k + 1) (sCoboundary k c) sigma = 0` for every degree `k : Nat` (including `k >= 5`, checked explicitly at `k = 5` and `k = 6` on `Delta^6` and `Delta^7`), plus cocycle/coboundary subgroup closure (`IsSCocycle`, `IsSCoboundary`, `sCoboundary_is_cocycle`).
2. **Degree `0 -> 1` graph coboundary adapter (`DER-13003`):** Show that pulling `sCoboundary 0 phi` back along the 1-simplex map of any `G : WalkHolonomy.Graph n m` (`0 |-> G.src e`, `1 |-> G.tgt e`) recovers `G.tgt` minus `G.src` (`sCoboundary0_matches_graph_d0`).
3. **Degree `1 -> 2` tetrahedron and degree `2 -> 3` pentachoron adapters (`DER-55`):** Construct explicit cochain adapters between `TetChain1` / `TetChain2` on `Fin 4` and `SCochain (Fin 4) 1` / `SCochain (Fin 4) 2` matching `HigherSimplicialCohomology.tet_coboundary_d1` (`sCoboundary1_matches_tet_d1`) and transporting the hollow-tetrahedron monopole non-exactness (`hollow_tet_monopole_nonexact_slice`), and between `PentCochain2` / `PentCochain3` / `Int` on `Fin 5` and `sCoboundary 2` / `sCoboundary 3` matching `pent_d2` and `pent_d3` (`sCoboundary2_matches_pent_d2`, `sCoboundary3_matches_pent_d3`).
4. **Degree `2 -> 3` mod-2 group bar coboundary adapter (`DER-206`):** Define the `Bool` (`xor`) inhomogeneous bar / homogeneous `Z/2`-equivariant cochain bridge in degrees `2 -> 3 -> 4`, showing `sCoboundaryMod2` recovers `Z2Associator.cob` (`barCoboundary2_matches_z2_cob`) and five-term coherence `Z2Associator.Coherent` (`barCoboundary3_zero_iff_z2_coherent`), so `Z2Associator.xyz` represents a nonzero degree-3 bar cohomology class.

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), build the explicit boundary/coboundary matrices of the full `N`-simplex `Delta^N` and hollow boundary sphere `dDelta^N` across degrees `0 <= k <= 6` (up to `Delta^6` with `7` vertices and `127` non-empty simplices, including `k = 5` with `7` facets on `dDelta^6 ~= S^5`), verify `d_{k+1} o d_k = 0` entrywise, check exactness on contractible `Delta^N` (`H^k = 0` for `1 <= k <= N`) via rooted cone homotopy `(s_r c)(v_0, ..., v_{k-1}) := c(r, v_0, ..., v_{k-1})`, and verify non-vanishing top cohomology `H^{N-1}(dDelta^N; Z) ~= Z` via the alternating orientation cocycle.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; explicit scope note recording `DER-14503` as the first derived slice toward `IMG-01` while non-abelian presheaf cohomology remains open; a `statement500` summary; and one required JSON record block.