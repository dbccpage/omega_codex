# Aleph slow walk

Review one Lean file at a time. Each model sees the same source, [project goals](GOALS.md), summaries of reviewed imports and a short account of progress across the project. You choose which review becomes part of the project record.

Start with the two GLM files. The first shows why a proposed law can fail while the target theorem still holds. The second lets you see what the reviewer remembers about that distinction.

## Set up once

Run these commands from the repository root in a Bash shell with Python 3.10 or newer.

```bash
cd experiments/.0_project_anomalon_codename_woland/aleph_slow_walk
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
cp -n .env.example .env
```

Open the local `.env` in an editor. Paste your OpenRouter key after the first equals sign. Use one model to start.

```dotenv
OPENROUTER_API_KEY=
OPENROUTER_MODELS=openai/gpt-4.1-mini
OPENROUTER_MAX_TOKENS=24000
```

For a second opinion, set `OPENROUTER_MODELS=openai/gpt-4.1-mini,z-ai/glm-5.3`. Use [OpenRouter model IDs](https://openrouter.ai/models) with JSON output support. The cap is per response. Environment variables override the file. To use an existing file, pass `--env-file /path/to/.env` to `ask`. Git ignores the local key file and review ledger.

## Review the first file

**1. Preview locally.** Check that the file, terms and project goals are the ones you intend to share.

```bash
python review.py status --glm
python review.py next --glm > packet.txt
```

Open `packet.txt`. The first source is `AnomalonHypothesis.lean`. The packet includes a JSON template and numbered Lean lines.

**2. Request drafts.** Only `ask` sends the packet to OpenRouter. Each listed model receives a separate billable request, in order. Each starts with the same packet. A model sees no other draft.

```bash
python review.py ask --glm
python review.py compare --glm
```

To use just one configured model, append `--model z-ai/glm-5.3` to `ask`. Repeating the command reuses successful drafts for that packet. If a request fails, the queue stays on this file. Check account usage before retrying an interrupted request. If output is cut short, increase the cap within the model’s limits or use the manual route below.

**3. Check the reasoning.** Read the comparison and open the printed JSON paths for declaration details. Look for `opI_target` and `opI_not_leftId`. A good review explains how applying the flip twice succeeds even though applying it once changes zero. Check the proposed gaps against the source.

**4. Accept one review.** Use the exact ID of a model whose draft you inspected.

```bash
python review.py record --glm --model openai/gpt-4.1-mini
python review.py next --glm > packet.txt
```

The next packet contains `AnomalonTrees.lean`. Look under `prior_reviews` to see how the accepted finding carried forward. Repeat steps 2–4. After the last file, run `status`, `map` and `gaps` instead of `next`.

To combine drafts, copy one to `reply.json`, edit it and use `python review.py record --glm --card reply.json` in step 4. Preserve `path`, `context` and outstanding gap IDs. Remove the original `_openrouter` receipt from a manual synthesis. You can also use `next` with your own LLM and record its JSON this way without an OpenRouter key.

## Walk the Aleph tree

Use the same mode throughout a review. Each mode keeps its own ledger.

| Mode | What enters the queue |
|---|---|
| `--glm` | The two Anomalon sources |
| `--sample` | The 26 bundled Aleph sources at the original revision |
| No mode flag | The checkout’s `fm/lean/Aleph` tree, ordered by imports with manifest order as the tie breaker |
| `--root /path/to/fm/lean/Aleph` | A specific checkout, including when using the downloaded kit |

For the full checkout, run these from the same directory. Inspect the packet before sending and the drafts before recording.

```bash
python review.py status
python review.py next > packet.txt
python review.py ask
python review.py compare
python review.py record --model openai/gpt-4.1-mini
```

Run `next` again to continue. Use `python review.py queue > scratch-order.csv` to inspect the order. The queue reads local sources to build the graph. Only the current source is included in a request. A large file must fit with the brief and response in the chosen model’s context. For a manual review of a large file, work through contiguous sections and consolidate a single card with original line numbers.

## Keep the project in view

- **Before starting**, read [GOALS.md](GOALS.md). Each review links its result to one or more goals and states what still needs a proof. Keep durable decisions and essential counterexamples in this brief. Editing it or `prompt.md` makes previous reviews stale.
- **At each file**, the packet carries the latest contribution, limit, outstanding gap count and an example next check per goal. It also carries short summaries for up to 12 direct imports, names any others and includes previous gaps for this file. Only recorded reviews contribute.
- **Every 25 files**, run the commands below. Read the goal map for areas with little evidence and the gap list for shared obligations. An empty goal is a reason to investigate coverage. A recorded card is a human review decision. Lean builds and axiom audits establish proof evidence.

```bash
python review.py map > goal-map.json
python review.py gaps > gaps.json
python review.py status
```

The ledger lives under `.aleph-reviews/<mode>/<round>/`. Keep a backup. Resume from the same directory or supply the same `--state` path. Source edits reopen the affected file and its import dependents. Changes to unrelated goal summaries affect future packets. Use `--round 02` consistently for a fresh pass and compare exported maps between rounds. Use `--environment` to track a change outside the scanned tree.

Missing Lean files stop the run. Extra files in a full checkout appear under `unlisted` and enter the queue without a manifest address. Use `status --strict` to require exact inventory agreement. Import scanning is heuristic. Verify unresolved imports and the actual build with Lean.

[GLM review and replay commands](GLM-review.md) · [Mathematical roadmap](method.md) · [Sample notes](sample-notes.md) · [Original inventory](inventory.csv)

Run `python finite.py` for the finite obstruction and minimization experiments. Run `python test_queue.py` and `python test_openrouter.py` for local checks with simulated model responses.
