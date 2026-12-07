# Genesis research prompt results

<!-- markdownlint-configure-file { "MD013": false } -->

The prompt archive that used to sit at `atlas/archive/000_genesis` is now the ANA-000, S(n), and MSS-N reading set inside [cosmos](0_jeremys_insanity/cosmos/cosmos.md#ana-000-reading). The rounds and seed prompts remain at commit `1bdb89977d6b9c05ac2942b101346630e58d1f88`.

## Read from U0 toward the cosmos

Start with the fold-and-swap exercise, then follow the worked chapters. Each starts with a prediction, gives the terms for checking it, and names what the result is enough to establish. The filing and grip chapters supply the examples that the later chapters build on.

| Chapter | What to try |
| --- | --- |
| [00 · Who is in scope?](reading_path/00_who_is_in_scope.md) | Keep the readings and the index fixed. Change who is in scope. |
| [01 · One report, two futures](reading_path/01_one_report_two_futures.md) | Make the same next move on two filing sheets. |
| [02 · Whose answer reached me?](reading_path/02_whose_answer_reached_me.md) | Check which live-looking strokes warrant an answer at a grip. |
| [03 · When two endings agree](reading_path/03_when_two_endings_agree.md) | Join four slips and try to assign each end one partner. |
| [04 · One repair for every completion](reading_path/04_one_repair_for_every_completion.md) | Find an edit after three teams report the same minimum price. |
| [05 · What survives a loop?](reading_path/05_what_survives_a_loop.md) | Turn a coin along a signed loop. Then price the edits. |
| [06 · What the model supplies](reading_path/06_what_the_model_supplies.md) | Change a Hamiltonian at the same point, then change the number of sectors at a shared edge. |

Run the new chapters' [finite controls](reading_path/check_slices.py) from the repository root:

```sh
python -B experiments/0_u0_u1_genesis_results/reading_path/check_slices.py
```

One question runs through these examples. **What must the parties retain to tell the difference that matters on their terms?** Try it on the two halted runs, where one cell is blank and the other marked. The same report leads to different contract answers. [Authorization programme](authorization_incompleteness/README.md)

Jeremy’s note on the direction of the work:

> I think the universe is not a container or a mind but it is something like that when seen altogether from a human [perspective]. Once we let go of our human view, the entire thing, though scary, is simple and beautiful.

This is a research perspective on the whole programme. The reading path asks at each step whose view supplies the comparison and what the parties can establish from within it.

| Read in this order | Try this first |
| --- | --- |
| [U0 and the cut](_archive/education_000_u0_eschaton/levels/07_swap_the_names.md) | Exchange the names on the slip. Find what the exchange preserves. |
| [Pre-Genesis](../../education/001_pregenesis/README.md) and [U1 Genesis](../../fm/lean/U1/README.md) | Which terms come with the mark? In U1’s two-entry run, keep the entries and remove the instance that tells their readings apart. |
| [What a record keeps](_archive/education_000_u0_eschaton/levels/10_does_tom_still_stand.md) and [who may use it](authorization_incompleteness/README.md) | Give Liv and Tom two sheets with the same joint verdict. Try Liv’s next filing on both. Then ask who may act on a checked receipt. |
| [MSS-N and S(n)](../../atlas/papers/000_genesis/docs/worked_examples_appendix.md) | Parse `<>` under two grammars. Name the task and the cost before you claim that a new glyph is necessary. |
| [Witnessed Difference](../../dag/derivations/06_wdp/der_158_wdp_kernel_join_common_invariant_alignment.md) | Let one reader merge A with B and another merge B with C. See what any report available to either reader must forget. |
| [Weights](../../dag/derivations/07_l1_emergence/README.md), [motion](../hamilton_noether_sources/start_here.md), and [curvature](../../atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/REGGE_WALK.md) | Price a change on two differently weighted edges. Then follow the added terms in the free-particle and Regge models. |

The [catalog](source_catalog.yaml) gives each stage a stable ID in `reading_path` and records reading prerequisites, an exercise, its terms, a result, an open question, and the source files and folders. Use the most specific matching folder to find where an unfamiliar file belongs in the reading. Start with the named files when you extend a stage. For a derivation, take the terms and source spans from the [Atlas packet](../../apps/codex_search/atlas/README.md) and record what a counterexample rules out.

### An arithmetic case study alongside the path

The [Dirichlet GRH projection study](../riemann_hypo/docs/grh-projection/README.md) applies the same questions about preservation and cost to arithmetic. A reflected pair can preserve a zero set while remaining off the critical line. A character can also descend through a reduction precisely when the reduction forgets only distinctions invisible to that character. To connect these ideas to the proof’s bound, the open MSS-N bridge needs a quantitative comparison on the same arithmetic family. The study points to the imported proof, the finite controls, and the [shared covolume candidate](../riemann_hypo/docs/grh-projection/candidate-lemma.md).

For a concrete example, `G_sym` proves that the rational polynomial `G(s) = s(s − 4)` has `G(s) = G(4 − s)` for every rational `s`. Its roots at 0 and 4 lie on opposite sides of the reflection center 2. The Python companion evaluates selected inputs. The remaining arithmetic question asks for cancellation in the genuine centered prime sum over all sufficiently large cutoffs. [Lean proof](lean4/FiveControls.lean) · [Python examples](code/five_controls.py) · [Open arithmetic estimate](../riemann_hypo/docs/grh-projection/paragraph_compression/GRH6_RESIDUAL.md)

The catalog keeps its 11,561-file inventory at the original pinned revision. The `related_files` list adds reading sources from the revision named by `organization_revision`, including recent finite record controls and the GRH files. It also lists the authorization manuscript at its new home and the evidence and implementations at their source paths. The case study records the separate verification of the compact GRH proof.

This collection holds independent responses to the [eight Genesis integration prompts](../../atlas/papers/000_genesis/docs/provenance_crosswalk.md). Open a prompt to see the exact input shared by all three agents, then open an answer and its provider receipt. The answers are research submissions for later comparison. Each author’s mathematical claims, proposed checks and project changes remain for separate review.

| Prompt and supplied evidence | Astra 6.2 · max | Fugu Ultra V2 · xhigh | NVIDIA Nemotron 3 Ultra |
| --- | --- | --- | --- |
| [1. What does the mark give its reader?](01_mark-and-reader/prompt.md) | [Answer](01_mark-and-reader/astra.md) · [Receipt](01_mark-and-reader/receipts/astra-01.json) | [Answer](01_mark-and-reader/fugu.md) · [Receipt](01_mark-and-reader/receipts/fugu-01.json) | [Answer](01_mark-and-reader/nemotron.md) · [Receipt](01_mark-and-reader/receipts/nemotron-01.json) |
| [2. When has a finite Genesis run actually finished?](02_finite-completion/prompt.md) | [Answer](02_finite-completion/astra.md) · [Receipt](02_finite-completion/receipts/astra-01.json) | [Answer](02_finite-completion/fugu.md) · [Receipt](02_finite-completion/receipts/fugu-01.json) | [Answer](02_finite-completion/nemotron.md) · [Receipt](02_finite-completion/receipts/nemotron-01.json) |
| [3. What would force one more glyph?](03_glyph-growth/prompt.md) | [Answer](03_glyph-growth/astra.md) · [Receipt](03_glyph-growth/receipts/astra-01.json) | [Answer](03_glyph-growth/fugu.md) · [Receipt](03_glyph-growth/receipts/fugu-01.json) | [Answer](03_glyph-growth/nemotron.md) · [Receipt](03_glyph-growth/receipts/nemotron-01.json) |
| [4. Can a receiving system both read and update the old answer?](04_read-and-update/prompt.md) | [Answer](04_read-and-update/astra.md) · [Receipt](04_read-and-update/receipts/astra-01.json) | [Answer](04_read-and-update/fugu.md) · [Receipt](04_read-and-update/receipts/fugu-01.json) | [Answer](04_read-and-update/nemotron.md) · [Receipt](04_read-and-update/receipts/nemotron-01.json) |
| [5. Who answered this choice?](05_who-answered/prompt.md) | [Answer](05_who-answered/astra.md) · [Receipt](05_who-answered/receipts/astra-01.json) | [Answer](05_who-answered/fugu.md) · [Receipt](05_who-answered/receipts/fugu-01.json) | [Answer](05_who-answered/nemotron.md) · [Receipt](05_who-answered/receipts/nemotron-01.json) |
| [6. Which Woland receipt can travel to an executor?](06_woland-receipt/prompt.md) | [Answer](06_woland-receipt/astra.md) · [Receipt](06_woland-receipt/receipts/astra-01.json) | [Answer](06_woland-receipt/fugu.md) · [Receipt](06_woland-receipt/receipts/fugu-01.json) | [Answer](06_woland-receipt/nemotron.md) · [Receipt](06_woland-receipt/receipts/nemotron-01.json) |
| [7. Can a reader reproduce the MUB verdict and its justification?](07_mub-leaf/prompt.md) | [Answer](07_mub-leaf/astra.md) · [Receipt](07_mub-leaf/receipts/astra-01.json) | [Weekly limit · pending](07_mub-leaf/receipts/fugu-01.json) | [Answer](07_mub-leaf/nemotron.md) · [Receipt](07_mub-leaf/receipts/nemotron-01.json) |
| [8. Which part of a frozen Genesis result can be reused?](08_frozen-genesis/prompt.md) | [Answer](08_frozen-genesis/astra.md) · [Receipt](08_frozen-genesis/receipts/astra-01.json) | [Weekly limit · pending](08_frozen-genesis/receipts/fugu-01.json) | [Answer](08_frozen-genesis/nemotron.md) · [Receipt](08_frozen-genesis/receipts/nemotron-01.json) |

The archive contains **8 Astra, 6 Fugu and 8 Nemotron answers** across eight prompts. Sakana declined prompts 07, 08 after its weekly subscription limit. Its receipts identify 2026-12-07 00:00 UTC as the next retry window.

## What was sent

Each call started a fresh conversation with one user message. Its UTF-8 bytes are in the corresponding `prompt.md`. All three providers received the same common instruction, numbered guide section (including its worked controls), local atlas packet, depth-two term cluster and selected source excerpts. Prompt 7 also includes per-pattern statuses for all 215 decisions across the 16 deposited leaves of MUB seed 2312. The providers received no tools or other agents’ answers in these requests.

NVIDIA served `nvidia/nemotron-3-ultra-550b-a55b` through its streaming chat-completions endpoint. Each request sent the saved prompt as the sole user message, used the provider’s default reasoning settings and allowed up to 16,384 output tokens. Its receipt records the returned model, finish reason and stream terminator.

The guide came from commit `5f82485f643f6ed0be130d170f2d2ecac7887490`, its cited repository edition from `4b4a7047869b1e378c9a4c0eeb54175c83df56a5`, and the local atlas packets from `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4`. Relative links quoted inside a prompt belong to the original source document at its cited revision. [Pinned guide](https://github.com/dbccpage/omega_codex/blob/5f82485f643f6ed0be130d170f2d2ecac7887490/atlas/archive/000_genesis/docs/corpus_integration_prompts.md)

## Reading an attempt

Each prompt folder has a `receipts/` directory. Each attempt records the requested model and effort, output cap, transport mode, request digest, and submission time. Completed attempts also identify the returned model, provider response ID, usage when reported, and digest of the answer text. The answer file contains the provider’s final text as returned. An incomplete attempt retains its own receipt and any partial answer. The guide’s example answers were visible to all three agents; agreement with those answers is not an independent discovery.

Run the offline check from the repository root:

```sh
python -B experiments/0_u0_u1_genesis_results/verify.py
```

An outstanding request produces a nonzero exit status. The check reconstructs each request from its prompt and settings, checks the answer bytes against their receipts, reconciles the index with the prompt folders, answers and attempts on disk, and reports the number of completed responses. The [batch index](batch.json) lists the participating agents and the eight input digests.

## Adding another agent

Reuse each `prompt.md` verbatim for a comparable run. Add a distinct agent or run name, its answer file, and its numbered receipts alongside the existing files. Record the run in the batch index and add an answer column here. A changed prompt or evidence packet belongs in its own edition with its own input digest. Leave interpretation and project decisions to the later comparison.

## Follow-up experiments

[What can a party recover from a finite record?](finite_record_controls/README.md) gives executable tests for predicting a next reading, distinguishing two tensors, and counting resets. It compares the prediction test with Liv and Tom’s two filing sheets.

- [Findings, next development steps, and research questions](FINDINGS_AND_ROADMAP.md) synthesizes the `D : X × X → R`, `Z : R → P`, `Z(D)` kernel, `S(n)` / `MSS-N`, the Codex progression, Finite Obstruction Calculus (including Regge and Dirichlet/Riemann zeta boundaries), and agentic AI findings.
- [Proposed canonical symbol and naming convention](NAMING_CONVENTION.md) resolves current symbol collisions (`S(n)`, `U0`/`U1`, `Genesis`, `D`, `Z`, `R`, `Q`) across new prose and future rename slices.
