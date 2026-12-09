# Woland v001 build prompt for Grok (versions 1–10, build v001 now)

This file is the prompt. Copy everything inside the fenced block below to Grok, working in `C:\Users\a343o\source\repos\omega_codex_1`.

Review this prompt for:
- the timebox in §1;
- the path rules in §2;
- the stop condition in §8.

The earlier edition of this file asked for a compression inventory, five to ten full outlines, and a one-file-at-a-time port before any working code. That plan is replaced. Its text is preserved in Git history.

---

````markdown
# WOLAND v001 — build it fast, mine operads and antibodies, attack one MUB prompt, then stop and open a PR

AuthorityEffect: None. authorized_by: None.
Checkout: `C:\Users\a343o\source\repos\omega_codex_1`. Run `git rev-parse HEAD`, `git rev-parse --abbrev-ref HEAD`, and `git status --short | Measure-Object -Line` first, and record them in your run notes.

The working tree is shared and has thousands of uncommitted changes from other sessions. Do not run `git add -A`, `git add .`, `git reset`, `git checkout .`, `git clean`, or `git stash`. Touch only the paths in §2.

## 1. Goal and timebox

Get a working Woland v001, not a perfect one. We will review v001, adjust it, and only then sign off v002 and start sprint planning.

| Phase | Budget | Output |
| --- | --- | --- |
| A. Read for inspiration | about 30 minutes, skim, no inventories | short notes inside the v001 design doc |
| B. Design: update v01 outline + roadmap for v002–v010 | about 45 minutes | 2 Markdown files |
| C. Build v001: Rust core + Python API + provider adapters | about 3 hours | compiling code, tests passing |
| D. Live run: operad mining, antibody mining, swarm attack on the MUB prompt | about 1–2 hours, $0 | run directory with transcripts, `operads.jsonl`, `antibodies.jsonl`, final answer |
| E. Commit, push, PR (do not merge) | about 20 minutes | PR URL |

If a phase runs over, cut scope, write down what you cut, and move on. A smaller v001 that runs end to end beats a larger one that does not.

## 2. Where things go (hard rules)

| What | Path | Rule |
| --- | --- | --- |
| v001 design docs and run evidence | `experiments\anomalon\omega_engine_moscow\woland_v0001\` | Write v001 design, roadmap and run outputs here. |
| Original design to update | `experiments\anomalon\omega_engine_moscow\woland_retinue_v01_outline.md` | Edit in place into the v001 design (see §4). |
| New Rust | `src\rust\omega_engine\woland_v001\` | The only place new Rust is written. |
| Python shared by all Woland versions | `anomalon\omega_engine\woland\` | Provider adapters, `.env` loading, transcript I/O. |
| Python for v001 | `anomalon\omega_engine\woland_v001\` | The v001 API, stages, mining, CLI. Imports from `anomalon\omega_engine\woland\`. |
| Rust to steal from (read only) | `code\rust\**` (including `code\rust\omega_engine\moscow\operads`, `code\rust\protocol\{operads,operad_canon,pfp_operads,epistemic_immune_system,pfp_immune,prompt_civilization}`, `code\rust\runtime\symbol_host_runtime`) and the archive `code\rust\anomalon\omega_engine\crates_rs\omega_woland` | Copy the ideas or the code you need into `src\rust\omega_engine\woland_v001\`. Never edit, link to, or add a Cargo path dependency on these folders. `code\rust\anomalon\` is an archive: never build or test it. |
| Python to steal from (read only) | the Anomalon repo's `omega_engine_woland` (local clone at `C:\Users\a343o\source\repos\anomalon\omega_engine_woland` if present, else https://github.com/dbccpage/anomalon/tree/main/omega_engine_woland) | Read `entrypoints/cli.py`, `runtime.py`, `use_cases/base_swarm/woland_swarm.py`, `use_cases/base_swarm/specializations.py`, `the_master_and_margarita/`. Copy ideas, not the whole package. |
| MUB test prompt (read only) | `atlas\papers\006_quantum_mechanics_and_gravity\006_mub\quantitative-gap\prompts\08_one_ray_torus.md` (on `origin/main`; if your checkout lacks it, read it with `git show origin/main:atlas/papers/006_quantum_mechanics_and_gravity/006_mub/quantitative-gap/prompts/08_one_ray_torus.md`) | Read only. Record its SHA-256 in every run receipt. Do not edit it. |

Rust workspace: make `src\rust\omega_engine\woland_v001\` its own small Cargo workspace with its own `Cargo.lock`. Do not add it to `code\rust\Cargo.toml`. Use only crates already in the local Cargo cache, such as `serde`, `serde_json`, `sha2` and `num-rational`. Check with `cargo build --offline` and do not add new network dependencies. Before any `cargo` command, run `Get-Process cargo,rustc -ErrorAction SilentlyContinue` and wait if another build is running.

Python: 3.12, standard library first. HTTP goes through `urllib.request`. Run tests with `py -3.12 -m pytest <path> --basetemp=<scratch dir>`.

## 3. Read for inspiration (Phase A, skim)

Skim these. Do not inventory them, and do not read all 906 files.
- `experiments\anomalon\omega_engine_moscow\woland_v0000\woland_swarm\`: `README.md`, `paper.md`, `decision_closure_register.md`, `losing_ideas.md`, `paper_claim_ledger.md`, `_survey\`, `0_asi\`.
- `experiments\anomalon\omega_engine_moscow\woland_v0000\{005_oewoland, architecture_review, swarm, swarm3_pilots}\` and `04_woland_workflows.md`: indexes and READMEs only.
- `experiments\anomalon\omega_engine_moscow\woland_v0001\` docs `00_index.md` through `90_decomposition_and_recomposition_blueprint.md` and `design\*.md`: skim headings for seats, stages, gates, operads, EIS and PCiv ideas.
- `experiments\anomalon\omega_engine_moscow\woland_crate_boundary_review.md` and `0_woland_retinue_solver.md`.

From the losing ideas and the decision register, list the three to five ideas v001 must not repeat. Write one line each, in the v001 design.

## 4. Design (Phase B)

### 4.1 Update `woland_retinue_v01_outline.md` into the v001 design

Keep the parts that still hold and replace the rest. Its "Observed Commits" and paths are stale, so check every path you keep against disk. The result must describe exactly what v001 builds and nothing more:

1. **Seats (five, blind).** `Construct`, `Discriminate`, `Check`, `Critique`, `Integrate`. For each seat give its role, its prompt template file, its response template (a JSON schema), and which model tier it uses.
2. **Stages (a small fixed pipeline).** For example `INTAKE → PROPOSE → CHECK → CRITIQUE → INTEGRATE → MINE → SEAL`. Give each stage's input, output and stop rule. At most 3 rounds per task.
3. **Prompt and response templates.** Store them as files under `anomalon\omega_engine\woland_v001\templates\`. Every response template is a JSON schema that the Rust core validates. A response that fails validation is recorded and retried at most once.
4. **Operad record.** A typed composition pattern seen in the run: `operad_id`, input colours, output colour, arity, the stage sequence that realized it, trace IDs, an outcome count (how often it led to a step that passed Check), and a residual note. Colours come from a closed list in Rust, such as `Prompt`, `Claim`, `Proof`, `Counterexample`, `Code`, `Audit`, `Receipt`. An undeclared colour is refused.
5. **Antibody record.** A detector learned from a failure: `antibody_id`, a trigger pattern (a regex or structured predicate), the failing witness (trace ID and excerpt), a benign control that must not trigger, and a status that is always `CANDIDATE` in v001. Before an antibody is kept, test it against a small panel of clean responses (negative selection). If it fires on a clean response, drop it and record why.
6. **Receipt.** One JSON receipt per run with these keys: `status`, `command`, `git_rev`, `input_sha256` (the MUB prompt), `models` (requested and returned ids), `calls`, `cost_usd` (must be `0`), `operads_found`, `antibodies_kept`, `antibodies_dropped`, `authority_effect: "None"`, `authorized_by: null`.
7. **What v001 leaves out.** For example the 22-seat retinue, Symbol Game host, EIS lockdown, PCiv evolution, Lean checking. One line each, with the version that picks it up.

### 4.2 Roadmap for v002–v010

Write `experiments\anomalon\omega_engine_moscow\woland_v0001\roadmap_v002_v010.md` with one short section per version (5–15 lines each): its goal, the one new capability over the previous version, its demo, and its falsifier. Draw on the v0000 and v0001 docs. These are drafts for review, so keep them brief. Most of your time goes to v001.

## 5. Build v001 (Phase C)

### 5.1 Rust: `src\rust\omega_engine\woland_v001\`

One binary, `woland_v001`, that reads JSON on stdin and writes JSON on stdout. It owns the deterministic parts:
- `validate`: check a seat response against its schema and the closed colour list.
- `canon`: canonical JSON plus SHA-256 for transcripts and receipts. Refuse floats in hashed fields.
- `mine-operads`: from a run's stage trace, group repeated stage-and-colour sequences into operad records with counts.
- `screen`: run candidate antibodies against a response panel and report matches. Negative selection drops antibodies that fire on the clean panel.
- `receipt`: assemble and hash the run receipt, and refuse `cost_usd != 0`.

Tests, using `cargo test --offline` in that folder. Include positive controls and at least three falsifiers that must fail. Examples:
- an undeclared colour is refused;
- a float in a hashed field is refused;
- an antibody that matches its own benign control is dropped;
- a receipt with nonzero cost is refused.

### 5.2 Python: `anomalon\omega_engine\woland\` and `anomalon\omega_engine\woland_v001\`

- `woland\providers.py`: NVIDIA NIM and OpenRouter chat adapters over `urllib.request`.
  - Load keys from the repo root `.env`: `NVIDIA_API_KEY`, `NVIDIA_BASE_URL`, the `NVIDIA_MODEL_*` names, and `OPENROUTER_API_KEY`. Never print, log, or write a key. Redact them in errors.
  - OpenRouter: use only `:free` models. Before each call, check the model's listed pricing, and refuse to call unless prompt and completion prices are both `"0"`.
  - Record the requested and returned model id for every call.
  - Handle HTTP 429 and timeouts by trying the next model in the tier list. Retry a call at most twice.
- `woland_v001\`:
  - `swarm.py`: the stage pipeline from §4.1, calling Rust `woland_v001` for validate, mine, screen and receipt.
  - `templates\`: the seat prompt and response templates.
  - `cli.py`: entry point, `py -3.12 -m anomalon.omega_engine.woland_v001.cli run --prompt <path> --out <run dir>`, plus a `--dry-run` that uses canned responses and makes no network calls.
- Tests: pytest. `--dry-run` covers the whole pipeline offline. Do not use mocks of Rust. Call the built binary.

## 6. Live run (Phase D)

Run v001 on the MUB prompt with free models only. Seat routing:
- `Construct` and `Integrate`: the strongest free models in the `.env` NVIDIA list, for example `NVIDIA_MODEL_NEMOTRON_3_ULTRA_550B_A55B`, `NVIDIA_MODEL_KIMI_K3_1_PRO`, `NVIDIA_MODEL_MISTRAL_LARGE_4_1T_A52B`.
- `Discriminate`, `Check` and `Critique`: a different family, either OpenRouter `:free` models or other NVIDIA models. That way a seat does not grade its own model's output.

Write everything to `experiments\anomalon\omega_engine_moscow\woland_v0001\runs\<UTC timestamp>_mub_one_ray_torus\`:
- `transcript.jsonl` with every prompt and response, keys redacted;
- `stage_trace.jsonl`;
- `operads.jsonl` and `antibodies.jsonl`, including the dropped ones and why each was dropped;
- `final_answer.md`, the Integrate seat's result in the format the MUB prompt asks for: a proof, or the smallest remaining lemma plus the blocking obstruction;
- `receipt.json`.

Check the swarm's output against the MUB prompt's own fences:
- every argument must say where it breaks in d = 4 and d = 5;
- no projection-only or moment-only argument;
- no Welch k = 1 / k = 2 confusion;
- no claim beyond "no common unbiased ray for an exact triple".

Each violation is antibody material. Feed it to mining.

Do not run the swarm more than three times. If all three runs fail, stop, keep the transcripts, and write down why.

## 7. What we will review (write it so this is easy)

In `experiments\anomalon\omega_engine_moscow\woland_v0001\V001_REVIEW_PACKET.md`, at most 2 pages:
1. The templates used (paths) and one example prompt/response pair per seat.
2. The stages as run, with the round count and each stop reason.
3. The operads found: table of id, colours, count, passed-Check rate.
4. The antibodies, kept and dropped: trigger, witness, benign control, panel result.
5. The MUB result: what the swarm produced, which fences it violated, and an honest status (`no progress`, `restated known obstruction`, `candidate lemma`, or `candidate proof needing verification`). A swarm transcript does not establish any mathematics. Say so.
6. Commands run and their exit codes: `cargo test --offline`, pytest, dry run, live run.
7. What you cut for time, and what v002 should change first.

## 8. Stop: commit, push, PR (Phase E)

Land only your paths. The shared tree is dirty, so use a clean worktree from `origin/main`:

1. `git fetch origin main`
2. `git worktree add -b feat/woland-v001 <scratch path> origin/main`
3. Copy only these paths into it:
   - `src\rust\omega_engine\woland_v001\` (without `target\`)
   - `anomalon\omega_engine\woland\`
   - `anomalon\omega_engine\woland_v001\`
   - `experiments\anomalon\omega_engine_moscow\woland_retinue_v01_outline.md`
   - your new files under `experiments\anomalon\omega_engine_moscow\woland_v0001\`: v001 design, `roadmap_v002_v010.md`, `V001_REVIEW_PACKET.md`, `runs\`
4. Stage each path by name: `git add -- <paths>`. Never commit `target\`, `__pycache__\`, `.env`, or any key.
5. Check `git diff --cached --name-status`, and report counts by A/M/D and by top-level folder.
6. Re-run `cargo test --offline` and the pytest dry run inside the clean worktree.
7. Commit, then `git push -u origin feat/woland-v001`, then open the PR. If `gh` fails with a certificate error, use the GitHub REST API with `gh auth token`.
8. **Do not merge.** Post the PR URL and stop.

## 9. Writing rules

- Use "terms" for the conditions a result holds on (`holds_on`, `supplies_terms`, `Receipt`). Do not write "admission", "presupposition", "known condition", "first principles", or "transcendental" in new prose.
- Do not use: proves, guarantees, mathematically verifies, fundamentally, true intelligence, impossible, universal, flawless, perfectly, clearly, obviously, simply, merely, weaponized.
- Passing tests show that the code does what the tests check. They are not mathematical results.
- End the v001 design and the review packet with: what it supports, what it does not support, the narrowest defensible claim, and the next test needed.
````

---

## Claim hygiene summary

1. **Supports:** A prompt for a time-boxed v001 build. It fixes where the design, the Rust (`src\rust\omega_engine\woland_v001`) and the Python (`anomalon\omega_engine\woland`, `anomalon\omega_engine\woland_v001`) go, says how to run free-model operad and antibody mining on the MUB prompt, and ends at a PR without a merge.
2. **Does not support:** Any built code, any run result, or that the listed free models are available at run time.
3. **Narrowest defensible claim:** The input paths the prompt names exist in the local checkout as of this edit. `anomalon\omega_engine\` and most of `woland_v0001\` are local only and not on `origin/main`. The MUB prompt is on `origin/main` from the same PR as this file.
4. **Next test needed:** Run the prompt in Grok and check the PR against §7.
