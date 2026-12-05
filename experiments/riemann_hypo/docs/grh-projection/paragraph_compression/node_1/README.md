# Node 1 · Can the endgame proof lose one more point?

**Ready for two fresh chats.** Each ZIP contains the model's prompt, the complete pinned grh-compact source and tools, the relevant research files, and a SHA-256 manifest. Send one ZIP per model. If the chat cannot inspect ZIP files, extract it and attach the needed files from `sources/` alongside the prompt. If you upload the packet, use this message.

> Follow the attached Node 1 prompt. Return both complete proofs in one HANDOFF_PACKET. Identify anything you could not check.

| Fresh chat | Send | First place to look | Save the unedited answer as |
|---|---|---|---|
| DeepSeek | [deepseek_n1.txt](deepseek_n1.txt) | Bound the prime sum more concisely. | `deepseek_n1_reply.txt` |
| GLM | [glm_n1.txt](glm_n1.txt) | Shorten the final inequality. | `glm_n1_reply.txt` |

Complete upload packets are [DeepSeek ZIP](deepseek_node_1_packet.zip) and [GLM ZIP](glm_node_1_packet.zip). The source contents are identical and come from the pinned revision below.

Both models get the same evidence and output fields. Their search directions differ. Keep the first chats independent. Record the model/version and mode shown in the interface, date, and any truncation or failed attempt separately from the original reply.

## What would count as progress?

At each place, the proof must show that the jet size covers the prime sum. Summing gives nonnegative height. Then the missing dimensions contribute a term of the form `(n − d) * height`. Since `n ≤ d`, that term can only lower the upper bound. This is why the old absolute-value estimate may be dispensable. The models must justify the sign and show that the family size `n` is positive before cancelling it.

The [source prompt DAG](https://github.com/dbccpage/omega_codex/blob/aeefcb2e1c3dbb20fb153a780829860d0d4aaec1/experiments/riemann_hypo/docs/grh-projection/paragraph_compression/FREE_MODEL_PROMPT_DAG.md) sets a strict target below 49,367. The [Route 1A study](https://github.com/dbccpage/omega_codex/blob/aeefcb2e1c3dbb20fb153a780829860d0d4aaec1/experiments/riemann_hypo/docs/grh-projection/paragraph_compression/README.md) uses a rational model in Lean 4.33. Node 1 requires proofs for the actual real-valued `Data P` in Lean 4.35. The [reference snippets](https://github.com/dbccpage/omega_codex/blob/aeefcb2e1c3dbb20fb153a780829860d0d4aaec1/experiments/riemann_hypo/docs/grh-projection/paragraph_compression/check_endgame_and_congruence.py#L629-L665) have a measured text score. Their elaboration remains unconfirmed here.

### The two ways to save a point

Let `S` and `M` be the Unicode character counts of the two single-line, comment-free replacements with no surrounding whitespace. The old declaration lies inside [ShortAndEnough.lean, line 14](../../../../lean4/grh-compact/src/New/Endgame/ShortAndEnough.lean#L14). Its neighbors contribute 48 + 4,271 = 4,319 characters. [New/Main.lean, lines 3–24](../../../../lean4/grh-compact/src/New/Main.lean#L3-L24) contribute 22 points before replacement. All other lines contribute 49,301 points.

```python
total = 49301 + (4319 + S + 99) // 100 + (M + 99) // 100
```

| Case | S | M | Edited line costs | Total |
|---|---:|---:|---:|---:|
| Earlier draft | 1,472 | 794 | 58 + 8 | 49,367 |
| DeepSeek target | 1,381 | 800 | 57 + 8 | 49,366 |
| GLM target | 1,481 | 700 | 58 + 7 | 49,366 |

The two target rows are length limits. Any split that meets the score and passes the proof checks qualifies.

## After both replies arrive

1. In a **new GLM chat**, use [n6_cross_review.txt](n6_cross_review.txt) with DeepSeek’s prompt and full reply. In a **new DeepSeek chat**, use the same review file with GLM’s prompt and full reply. Ask for the N6 review only. Save the verdicts separately, with the reviewer and candidate named.
2. Check any alleged defect locally. For a confirmed local error, send the precise defect to the original writer for one repair. Preserve both versions and cross-review the repair. A mixed pair of snippets is a new candidate.
3. For N7, inspect the proposed code, then stage only the two edits in an isolated copy of the pinned project. Run the original [text checks](../../../../lean4/grh-compact/tools/ci_text_checks.py) and [counter](../../../../lean4/grh-compact/tools/leaderboard_count.py) on its `src`. Require zero refusals, zero flags, unchanged imports and public statements, and a score of 49,366 or less.
4. Check for competing builds and use the matching cache. From the isolated project run `lake build New.Endgame.ShortAndEnough New.Main Main` with Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Check the theorem types and `#print axioms` against the baseline, excluding `sorryAx` and new assumptions. Record the candidate digests, commands, output and any unrun gate. A web verdict gives no authority to change the frozen edition.

## Preparation receipt

- Omega Codex revision `aeefcb2e1c3dbb20fb153a780829860d0d4aaec1`. Frozen `grh-compact/src` Git tree `6d1a5e54c90781060c3af73ccf28e1ff3e733569`. See the source [notice](../../../../lean4/grh-compact/NOTICE) and [license](../../../../lean4/grh-compact/LICENSE).
- Checked both prompts against the six Node 1 fields, 25 source excerpts, two exact replacement spans and two reference strings at that revision.
- Replayed the counter on the frozen tree (49,372) and the earlier draft in scratch (49,367). The draft had zero text refusals and zero flags. Tested each target width and both one-character overruns using the counter’s line costs. All 794 frozen Lean files were byte-identical afterward.
- No requests sent, no new candidate or cross-review, no Lean build. These files prepare a proof-compression exercise. They make no new claim about GRH.

SHA-256 of each prepared prompt in UTF-8 with LF line endings, including the final newline.

```text
3be7370154b6f047097f24b6dae75eace6499087f861a2b3491745f740560777  deepseek_n1.txt
5baab8fe45db36cd258ae499193ddbe6f1804b195903405421d89dacd92623b1  glm_n1.txt
d19787c9fc717bbcd513c5df859fba8a1ca4f552d2179a538bac617661d92cd5  n6_cross_review.txt
```

## Free API trial

The providers received the self-contained prompt text. The ZIPs above are for
manual upload and were omitted from the API requests.

| Route | Outcome |
| --- | --- |
| Gemini 2.5 Flash | HTTP 404. Gemini recommended Flash-Lite. |
| Gemini 3.5 Flash-Lite | Returned the 49,367-point draft with proof holes in the readable version. |
| Gemini 3.8 Flash | Returned a complete candidate. The repository counter measured 49,365 and the text gate reported zero refusals and zero flags. |
| Gemini 4 Hydrogen | All three requests returned HTTP 503. |
| Nemotron 3 Ultra | Hit the output limit. The run with thinking disabled returned a truncated handoff. |
| ERNIE 5.5 Flash Preview | Hit the output limit before returning a final answer. |

The Gemini 3.8 candidate calls `sum_ite_le_sum_prefix`, which was absent from the
pinned GRH and Mathlib sources. The Lean build stopped in imported modules when
it could not read cached Mathlib artifacts. It never reached the candidate.
The 49,365 is a text score and Lean verification remains open.
