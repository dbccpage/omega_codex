Seat on Woland v001. Derivation NEXT-W-1 from the MUB DAG on omega_codex main.

Title: Prove the indexed physical gap in Lean on the reflected tile, then on the entire Fourier family.

Tile: a in [-7/128, -5/96], b in [11/96, 15/128]. Scale S = 1048576. Collar ±3/2000.

The bridge `slice_collar_no_four_mub_of_ray_cover` in `fm/lean/Math/MUB/ReflectedSlices.lean` concludes there is no 4-MUB extension only when three witnesses are supplied: hroot (five root arcs whose frames cover [0, 1] and are good), hray (`CertifiedRay` of those arcs), and hclique (`checkBipartite6Clique = true`). Those three terms are hypotheses. They are not constructed in that file.

Already checked in that file: the exterior of the root box is discharged, the conjugate enclosure is correct, and `slice_collar_excludes_corner_box` shows that a dephased flat vector with phases in [0, 1/64]^5 is not at squared overlap 1/6 against column 1. `DeltaBandTransfer.lean` extends that corner to every δ with 0 ≤ δ ≤ 1/144.

Return one JSON object and no other text. Keys exactly:
seat, colour, trace_id, supports_full_tile_cover, corner_box_excluded, missing_witness, claim_text, breaks_d4, breaks_d5, projection_only, moment_only, welch_k

colour is one of Claim, Counterexample, Audit, Proof, Code.
supports_full_tile_cover is true only if a completed CertifiedRay for this tile is named. Otherwise false.
missing_witness is one of hroot, hray, hclique, none.
projection_only and moment_only are booleans.
welch_k is unset, k1, k2, or other.
breaks_d4 and breaks_d5 say where a dimension-6 tile argument stops applying in dimension 4 and in dimension 5.
Do not claim N(6) = 3. Do not claim the full tile is covered.
