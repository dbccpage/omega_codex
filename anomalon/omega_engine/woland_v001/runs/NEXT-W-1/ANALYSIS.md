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
- `slice_collar_no_four_mub_of_ray_cover` concludes there is no 4-MUB extension only after `hroot`, `hray` (`CertifiedRay` of five root arcs covering `[0, 1]`), and `hclique` (`checkBipartite6Clique = true`) are supplied. Those three terms are hypotheses. This file does not construct them. Those three witnesses are the exact exclusion bridge.
- `indexed_witness_of_deltaBandCoverCert` in `DeltaBandTransfer.lean` is the indexed quantitative statement. It also takes a `DeltaBandCoverCert`, `0 < δ < 1/6`, and the margin inequalities `13*δ ≤ γH`, `6*δ ≤ γOrth`, and `13*δ ≤ γCross`. The three witnesses do not supply that certificate.

The DAG next check is still the `[0, 1]^5` cover on this tile, then the 725 active tiles and index-preserving Fourier transport. This pass did not add that cover.

## Panel

Models named in `C:\Users\a343o\Downloads\MODELS.md`. OpenRouter calls were sent only when the listed prompt price and completion price were the string `"0"` and the id ended in `:free`. Fugu was not called: `FUGU_BASE_URL` is unset. NVIDIA ids copied from the OpenRouter `:free` names returned HTTP 404 on the NIM base. Groq returned HTTP 403. `gemini-4-hydrogen` returned HTTP 503. `particle-ai/particle-1:free` returned HTTP 429.

`gemini-3.8-flash` and `z-ai/glm-5.3-flash` timed out. The handler that stored those rows wrote `provider` `unknown` and an empty model. This offline pass paired the two rows, in file order, with the two MODELS entries that had no other row: `nvidia/z-ai/glm-5.3-flash`, then `gemini/gemini-3.8-flash`. Each row has `identity_source` `request_list`. That pairing is not a record of which socket timed out.

Seven calls returned JSON objects. Mining now keeps a reply only when it has the prompt's exact keys. `colour` must be Claim, Counterexample, Audit, Proof, or Code. `seat` and `trace_id` must be the assigned strings, and `trace_id` is not coerced from a number. `breaks_d4`, `breaks_d5`, and `claim_text` must be non-empty strings: the prompt says the break fields say where a dimension-6 argument stops.

Five objects passed. Each sets `supports_full_tile_cover` to false and `corner_box_excluded` to true. They still split on `missing_witness` (`hroot`, `hray`, or `hclique`). The bridge needs all three.

Two objects stay in `panel.jsonl` with `validation_errors` and are not mined:

- `command-a-reasoning-08-2025`: `breaks_d4` and `breaks_d5` are empty strings.
- `recursive/flint-v1.1:free`: `breaks_d4` and `breaks_d5` are booleans. The claim text says there is no 4-MUB extension for the tile. That sentence does not follow from the bridge, and the booleans say the cover is unsupported. The row is not in an operad.

The host check still looks only at the two booleans of the validated rows. It stored `check_passed` true. It did not read `claim_text`. `outcome_count` 1 counts that boolean check.

## Operads

`woland_v001 mine-operads` was run again offline on the five validated proposal traces and the host check. No provider was called. The prose is not part of the hash. The operad id also omits `trace_ids`, so a Prompt → Audit proposal keeps its id when a member drops out.

`as-recorded/` keeps the earlier files byte for byte. That host operad was `op_93a089022dc45e78e4576e96da6af66d288326f034f97ba3a3faf36ecef5df6b`, with input colours `Audit, Claim` and arity 2. A set of colours had collapsed six Audit replies and one Claim into the same signature a two-reply panel would have received.

| operad_id | stages | colours | traces | outcome_count |
| --- | --- | --- | --- | --- |
| `op_a755e66d44ad9dbb8302fab5161865f7262b671f6055e2d37eaead3ea241a18e` | PROPOSE | Prompt → Audit | 4 | 0 |
| `op_7b56f58e6743300c26d146e07aa6146a2fcd86c0c0670e7730bd64c7b68733b9` | PROPOSE | Prompt → Claim | 1 (`command-a-plus-05-2026`) | 0 |
| `op_97f2f4a6ee01dd786c7ea39c686b3043efd36dfb513b732e8cd3356c50cad546` | PROPOSE CHECK | Audit, Audit, Audit, Audit, Claim → Audit | host check, arity 5 | 1 |

The host signature is the sorted list of one colour per validated reply. Arity is 5, the number of replies, not the number of distinct colours.

Inside the Audit operad:

- `muse-ember-1.1:free` and `nemotron-3.5-super-vl:free` restate the conditional bridge and the corner exclusion. Their `breaks_d4` and `breaks_d5` name the dimension-6 overlap and the 6-clique as the stop.
- `nemotron-3-ultra-550b-a55b:free` also says the three witnesses are absent, and then says dimension 4 has no 4-MUB question because the maximum is 3. That second sentence is not the stop the prompt asked for. A complete set in dimension 4 has five bases. The sentence stays inside the Audit operad.
- `north-mini-code-1.0` returns the node title as the claim and the string `none` for both breaks. The string is non-empty, so the schema keeps the row. It does not name the dimension stop.

The separate Claim operad is `command-a-plus-05-2026`. It says the indexed gap holds, and also that the missing witnesses block a 4-MUB conclusion. The first clause is the overreach. `breaks_d4` and `breaks_d5` are the string `δ = 1/144`, which names the corner range and does not say where the tile argument stops.

`projection_only: true` on muse-ember is an antibody flag on a mined trace. It did not create an extra operad. `projection_only: true` on command-a-reasoning and `moment_only: true` on flint sit on rows the schema rejected, so they are not mined traces. Status stays a candidate. Nothing was promoted.

There is no eight-letter DDC tape. The mined stages are `PROPOSE` and `PROPOSE CHECK`.

## Result

The corner exclusion on this reflected tile stands as written in the two Lean files. The indexed gap for the whole tile does not. The three witnesses would establish only the exact exclusion bridge. The indexed quantitative gap still needs the `DeltaBandCoverCert` and the margin inequalities named above. `NEXT-W-1` stays `OPEN` until a later pass supplies `hroot`, `hray`, and `hclique` for `sliceHconj` and then repeats the pattern on the remaining active tiles. This panel does not state `N(6) = 3`.

A later run pivots if a `CertifiedRay` for this tile appears in Lean, or if a vector in the corner box `[0, 1/64]^5` meets squared overlap `1/6` against column 1 inside the collar. A Proof-coloured trace with `supports_full_tile_cover` true would be a third pivot, and it would be a new operad only because the colour changed.

## Claim boundary

1. **Supports:** The DAG selection of `NEXT-W-1`, the corner-box statements named above, the conditional shape of `slice_collar_no_four_mub_of_ray_cover`, the extra hypotheses on `indexed_witness_of_deltaBandCoverCert`, and the three operad ids mined after schema validation.
2. **Does not support:** A cover of `[0, 1]^5` on the reflected tile, an indexed gap for every omitted cross edge of that tile, a result for all 725 tiles, `N(6) = 3`, or an identification of which timeout belonged to which model beyond the request-list pairing.
3. **Narrowest defensible claim:** On the files read here, the reflected-tile corner is excluded against column 1, the full-tile exact bridge still waits on `hroot`, `hray`, and `hclique`, and the indexed gap also waits on the quantitative certificate and the three margin inequalities.
4. **Next test:** Construct those three witnesses for `sliceS` and `sliceHconj`, accept the 51-label reflected fixture, and reject a rehashed one-label cover whose graph still passes.
