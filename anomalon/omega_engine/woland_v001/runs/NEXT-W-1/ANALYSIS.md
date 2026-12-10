# NEXT-W-1 panel

**AuthorityEffect:** None
**authorized_by:** null

Source node: `NEXT-W-1` in `derivations_dag.json` on `main` (schema 1.4.0, baseline `375396f99ad9747978c1863a9ff5450151a46ef3`). It is the first node in that file whose status is `OPEN` and whose dependencies are already closed: `FOURIER-INDEX-GAP` is `CERTIFIED`, `FOURIER-TRANSPORT` is `ANALYTIC`.

Nothing in this directory was written under `atlas/papers/.../006_mub/`.

## What the Lean file already contains

Read from `fm/lean/Math/MUB/ReflectedSlices.lean` and `fm/lean/Math/MUB/DeltaBandTransfer.lean`.

The reflected tile is `a ∈ [-7/128, -5/96]`, `b ∈ [11/96, 15/128]`, scale `S = 1048576`, collar `±3/2000`.

- `sliceTree_exterior_discharged` sends the root box, once `omegaFT` holds, into that active collar.
- `sliceHconj_correct` certifies the integer conjugate enclosure.
- `slice_collar_excludes_corner_box` shows a dephased flat vector with phases in `[0, 1/64]^5` is not at squared overlap `1/6` against column 1.
- `slice_collar_excludes_corner_box_delta` gives the same corner for every rational `δ` with `0 ≤ δ ≤ 1/144`.
- `slice_collar_no_four_mub_of_ray_cover` concludes there is no 4-MUB extension only after `hroot`, `hray` (`CertifiedRay` of five root arcs covering `[0, 1]`), and `hclique` (`checkBipartite6Clique = true`) are supplied. Those three terms are hypotheses. This file does not construct them.

The DAG next check is still the `[0, 1]^5` cover on this tile, then the 725 active tiles and index-preserving Fourier transport. This pass did not add that cover.

## Panel

Models named in `C:\Users\a343o\Downloads\MODELS.md`. OpenRouter calls were sent only when the listed prompt price and completion price were the string `"0"` and the id ended in `:free`. Fugu was not called: `FUGU_BASE_URL` is unset. NVIDIA ids copied from the OpenRouter `:free` names returned HTTP 404 on the NIM base. Groq returned HTTP 403. `gemini-4-hydrogen` returned HTTP 503. `gemini-3.8-flash` and `z-ai/glm-5.3-flash` timed out. `particle-ai/particle-1:free` returned HTTP 429.

Seven calls returned schema-shaped JSON. Every one of them set `supports_full_tile_cover` to false and `corner_box_excluded` to true. They did not agree on the missing witness: the strings were `hroot`, `hray`, or `hclique`. The bridge needs all three.

The host check looked only at those two booleans. It stored `check_passed` true. It did not read `claim_text`.

## Operads

`woland_v001 mine-operads` grouped the seven proposal traces and the host check into three operads. The prose is not part of the hash.

| operad_id | stages | colours | traces | outcome_count |
| --- | --- | --- | --- | --- |
| `op_a755e66d44ad9dbb8302fab5161865f7262b671f6055e2d37eaead3ea241a18e` | PROPOSE | Prompt → Audit | 6 | 0 |
| `op_7b56f58e6743300c26d146e07aa6146a2fcd86c0c0670e7730bd64c7b68733b9` | PROPOSE | Prompt → Claim | 1 (`command-a-plus-05-2026`) | 0 |
| `op_93a089022dc45e78e4576e96da6af66d288326f034f97ba3a3faf36ecef5df6b` | PROPOSE CHECK | Audit, Claim → Audit | host check | 1 |

Six Audit replies share one operad. Inside that operad:

- `muse-ember-1.1:free` and `nemotron-3.5-super-vl:free` restate the conditional bridge and the corner exclusion. Their `breaks_d4` and `breaks_d5` name the dimension-6 overlap and the 6-clique as the stop.
- `nemotron-3-ultra-550b-a55b:free` also says the three witnesses are absent, and then says dimension 4 has no 4-MUB question because the maximum is 3. That second sentence is not the stop the prompt asked for. A complete set in dimension 4 has five bases. The sentence stays inside the Audit operad.
- `command-a-reasoning-08-2025` and `north-mini-code-1.0` return the node title as the claim and leave the dimension break empty or as `none`.
- `flint-v1.1:free` writes "There is no 4-MUB extension for the tile" while its own booleans say the cover is unsupported and `hroot` is missing. That sentence does not follow from the bridge. It is in the same Audit operad as the careful replies, because the colour matches.

The separate Claim operad is `command-a-plus-05-2026`. It says the indexed gap holds, and also that the missing witnesses block a 4-MUB conclusion. The first clause is the overreach. `breaks_d4` and `breaks_d5` are the string `δ = 1/144`, which names the corner range and does not say where the tile argument stops.

`projection_only: true` on muse-ember and command-a-reasoning, and `moment_only: true` on flint, are antibody flags on those traces. They did not create extra operads. Status stays a candidate. Nothing was promoted.

There is no eight-letter DDC tape. The mined stages are `PROPOSE` and `PROPOSE CHECK`.

## Result

The corner exclusion on this reflected tile stands as written in the two Lean files. The indexed gap for the whole tile does not. `NEXT-W-1` stays `OPEN` until a later pass supplies `hroot`, `hray`, and `hclique` for `sliceHconj` and then repeats the pattern on the remaining active tiles.

A later run pivots if a `CertifiedRay` for this tile appears in Lean, or if a vector in the corner box `[0, 1/64]^5` meets squared overlap `1/6` against column 1 inside the collar. A Proof-coloured trace with `supports_full_tile_cover` true would be a third pivot, and it would be a new operad only because the colour changed.

## Claim boundary

1. **Supports:** The DAG selection of `NEXT-W-1`, the corner-box statements named above, the conditional shape of `slice_collar_no_four_mub_of_ray_cover`, and the three operad ids mined from this panel.
2. **Does not support:** A cover of `[0, 1]^5` on the reflected tile, an indexed gap for every omitted cross edge of that tile, a result for all 725 tiles, or `N(6) = 3`.
3. **Narrowest defensible claim:** On the files read here, the reflected-tile corner is excluded against column 1, and the full-tile bridge still waits on `hroot`, `hray`, and `hclique`.
4. **Next test:** Construct those three witnesses for `sliceS` and `sliceHconj`, accept the 51-label reflected fixture, and reject a rehashed one-label cover whose graph still passes.
