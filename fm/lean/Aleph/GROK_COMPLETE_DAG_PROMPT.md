# Grok prompt: finish `fm/lean/Aleph` from the cosmos DAG, then archive the AnomalonCosmos sources it supersedes

Copy everything inside the fenced block to Grok, working in `C:\Users\a343o\source\repos\omega_codex_1`.

Review two parts of the prompt before you send it:

- the archive rule in §5;
- the stop condition in §7.

````markdown
# ALEPH — finish the library from the cosmos DAG, archive what it supersedes, then open a PR

AuthorityEffect: None. authorized_by: None.
Checkout: `C:\Users\a343o\source\repos\omega_codex_1`.
- Before you start, run `git rev-parse HEAD`, `git rev-parse --abbrev-ref HEAD` and `git status --short | Measure-Object -Line`, and record the results.
- The working tree is shared and has many uncommitted changes from other sessions.
- Do not run `git add -A`, `git add .`, `git reset`, `git checkout .`, `git clean` or `git stash`.
- Touch only `fm/lean/Aleph/**`, `fm/lean/Aleph.lean`, the `Aleph` entry in `fm/lean/lakefile.toml`, and the archive moves in §5.

## 0. Fugu

Use .ENV and Fugu Max or Fugu Ultra V2 to help review code or build new files or solve the most difficult problems.

If you want to split up the work, then I suggest also trying the free and good models on NVIDIA and OPENROUTER whose keys also work.

You may try Gemini and the new Gemini 4 Hydrogen and other available free tier models to see if they work.

Cerebras is also good, but results are not always trustworthy.

## 1. Goal

`fm/lean/Aleph` is the new single Lean library for the whole Anomalon/Omega Cosmos. Its first ten files exist:
- `Mark`, `PreGenesis`, `TwoRules`, `Collision`, `Decoder`;
- `Ladder/Apartness`, `Ladder/Tally`, `Ladder/Signed`, `Ladder/Ratio`;
- `Features`.

`fm/lean/Aleph.lean` imports all of them. `fm/lean/lakefile.toml` declares `[[lean_lib]] name = "Aleph"`, with `srcDir = "."` and `roots = ["Aleph"]`.

Your job has two parts:
1. Build the rest of the library so that every section in the cosmos DAG has a home in `fm/lean/Aleph`.
2. Move the AnomalonCosmos Lean files the library has absorbed, or learned from without using, into the archive, without breaking any live build.

## 2. Sources (read only)

- **Target list:** `fm/lean/AnomalonCosmos/TheLibraryOfBabel/cosmos_dag/anomalon_cosmos_dag.json`.
  - `aleph_sections` has 24 entries, `aleph:sec_0` … `aleph:sec_20` including `0A`, `3A` and `11A`. Each gives its title, rung `R0`–`R7`, the line span in `aleph_001.lean`, and theorem counts.
  - `edges.internal_section` gives the order between sections.
  - `file_nodes` has 807 entries. Each gives `path`, `pillar` (`atlas`, `U0`, `U1` or `aleph_001`), `rung`, `lifecycle`, `norm_sha16`, imports and `sample_theorems`.
  - `audits` lists 16 exact-duplicate clusters, 51 drifted forks, 35 repeated theorems, 50 files that use `Classical` and 39 that use Mathlib.
  - `edges.crosswalk_bridge` maps atlas, U0 and U1 files onto Aleph sections.
- **Inspiration:**
  - `fm/lean/AnomalonCosmos/TheLibraryOfBabel/aleph_001.lean` (11,729 lines);
  - `fm/lean/AnomalonCosmos/TheAleph/aleph.lean` (5,051 lines). It is due for deletion once the first ten files are in place. If it is gone, read it with `git show origin/main:fm/lean/AnomalonCosmos/TheAleph/aleph.lean`.
- **Pillars to fold in:**
  - `fm/lean/AnomalonCosmos/U0` (31 files) and `U1` (258);
  - the AnomalonCosmos subfolders `WitnessedDifference` (209), `CognitiveWarfare` (34), `loose_files` (57), `Research` (12), `AlphaEngine` (5), `WdpReasoning` (4), `LGGR` (3), `Imported` (3), `ExternalHosts` (2), `Authorization` (1);
  - the 75 root `.lean` files in `AnomalonCosmos`;
  - the atlas Lean under `atlas/papers/000_anomalon_cosmos/ANA-*`.

## 3. How to build each file

1. Work in DAG order: follow `edges.internal_section` and the rungs `R0 → R7`. A file imports only `Aleph.*` modules that already exist.
2. **Keep files small.** One idea per file, at most about 150 lines. Split large sections into a folder. For example:
   - §3A (S(n) arithmetic, 455 theorems) becomes `Aleph/SN/*`;
   - §5–§12 become `Aleph/Learner/*`, `Aleph/Memory/*` and `Aleph/Pool/*`;
   - §13–§17 become `Aleph/CogOps/*`;
   - §18 becomes `Aleph/LGGR/*`;
   - §19 becomes `Aleph/AlephZero/*`.
   Never paste a large block of the source into one file.
3. **Pick, do not copy wholesale.** For each section, take its `sample_theorems` and the crosswalked U0, U1 and atlas files. Keep one version of each result:
   - for an exact-duplicate cluster or drifted fork, keep the cleanest version and record the others;
   - for a repeated theorem, keep one statement.
4. **Lean core only:** toolchain `v4.33.0`, no Mathlib. If a result needs Mathlib, or is one of the 50 that use `Classical`, either restate it without them or leave it out and record it in the ledger (§6). Do not add a Mathlib dependency to `Aleph`.
5. **Banned in proofs:** `sorry`, `admit`, new `axiom`, `native_decide`. Each file starts with a module docstring that gives:
   - what the file defines;
   - `AuthorityEffect: None.`;
   - the terms its results hold on;
   - the DAG section id and the source files it restates.
6. Add every new module to `fm/lean/Aleph.lean`, with its DAG section in the index table.
7. **Check as you go:**
   - after each file, run `lake build Aleph.<Module>` from `fm/lean`;
   - after each rung, run `lake build Aleph`;
   - before running `lake`, check `Get-Process lake,lean -ErrorAction SilentlyContinue` and wait if another build is running;
   - never run a full `lake build` of every library;
   - fix errors in the file you just wrote, and do not weaken a statement just to make it compile without recording that you did.
8. **Last file:** `Aleph/AxiomReport.lean` (§20) runs `#print axioms` on the headline theorem of each module. Record the output in the ledger.

## 4. Coverage target

You are done building when every one of the 24 `aleph_sections` maps to at least one `Aleph` module. Every one of the 807 `file_nodes` must then have one disposition in the ledger:
- `ABSORBED` (its result is restated in a named `Aleph` module);
- `LESSON_ONLY` (it informed a module but none of its results were kept);
- `DUPLICATE_OF <path>`;
- `OUT_OF_SCOPE_MATHLIB`, `OUT_OF_SCOPE_CLASSICAL` or `SCAFFOLD`;
- `KEEP_LIVE` (something outside AnomalonCosmos still imports it; see §5).

If time runs out, stop at the end of a rung with `lake build Aleph` green, and leave the remaining rows as `PENDING`.

## 5. Archive rule (only after `lake build Aleph` is green)

Archive a file under `fm/lean/AnomalonCosmos/**` only when all of these hold:
1. Its ledger disposition is `ABSORBED`, `LESSON_ONLY`, `DUPLICATE_OF`, `SCAFFOLD`, `OUT_OF_SCOPE_MATHLIB` or `OUT_OF_SCOPE_CLASSICAL`.
2. No file outside the set you are archiving imports it.
   - Check `git grep -n "^import <Module>"` across all of `fm/lean`, including `ProofChecks`, `Derivations`, `Math`, `Sciences` and `Tfqm`.
   - Example: `ProofChecks/DerivationSources/N09Information/Der9109/Evidence/E5Oracle.lean` imports `WitnessedDifference.LggrINormalForms`, so that file stays `KEEP_LIVE` unless you also repoint the importer, which is out of scope.
3. It is not listed in a root of a non-AnomalonCosmos `[[lean_lib]]`.

Expect many files to be `KEEP_LIVE`. A rough count at handoff found about 437 files outside `fm/lean/AnomalonCosmos` with an `import` line naming one of these prefixes: `WitnessedDifference`, `U0`, `U1`, `CognitiveWarfare`, `LGGR`, `WdpReasoning`, `PrimitiveDifference`, `AlphaEngine`, `Research`, `TheAleph`, `TheLibraryOfBabel`. Compute the exact importer set per module before you move anything.

To archive, move the file with `git mv` to `fm/lean/Archive/AnomalonCosmos/<same relative path>`.
- Archived files are not built.
- Remove each archived module from the `roots` and `globs` of the `AnomalonCosmos*` libraries in `fm/lean/lakefile.toml`: `AnomalonCosmos`, `AnomalonCosmosU0`, `AnomalonCosmosU1`, `AnomalonCosmos19L57G1` and `AnomalonCosmosLoose`.
- Do not add them to `AnomalonCosmosArchive`.
- Do not delete any file.
- Do not move `TheLibraryOfBabel/cosmos_dag/**`. The DAG and its explorer stay as the reference.
- Leave `aleph_001.lean` in place, and record it as `ABSORBED` or `PENDING` section by section.

After the moves:
- run `lake build Aleph` again;
- run `lake build` for each remaining `AnomalonCosmos*` library whose roots you edited;
- run `lake build` for each library that held a `KEEP_LIVE` importer.

All must pass. If any fails, undo that move (`git mv` back) and record it as `KEEP_LIVE`.

## 6. Ledger and review packet

- `fm/lean/Aleph/LEDGER.tsv`, one row per `file_node`, with columns `path | pillar | rung | aleph_section | disposition | aleph_module | archived_to | note`. Also list the dropped duplicates and forks, and every theorem left out with the reason.
- `fm/lean/Aleph/README.md`, at most 2 pages:
  - the module tree by rung;
  - counts by disposition;
  - the `lake build` commands run and their exit codes;
  - the axiom report summary;
  - what was left `PENDING`.
  End it with four items: what it supports, what it does not support, the narrowest defensible claim, and the next test needed.

## 7. Stop: commit, push, PR (do not merge)

1. `git fetch origin main`, then `git worktree add -b feat/aleph-library <scratch> origin/main`.
2. Replay only your changes into that worktree:
   - `fm/lean/Aleph/**`, `fm/lean/Aleph.lean`;
   - the `lakefile.toml` hunks;
   - the `git mv` archive moves.
   Check that the moved files exist there. Some AnomalonCosmos files may be untracked on `origin/main`; if so, record them, and leave them out of the PR rather than adding unreviewed sources.
3. Stage each path by name. Check `git diff --cached --name-status` and report counts by A/M/D/R and by top-level folder. Never commit `.lake/`.
4. In the clean worktree, run `lake build Aleph` and the edited `AnomalonCosmos*` libraries again.
5. Commit, then `git push -u origin feat/aleph-library`, then open the PR. If `gh` fails with a certificate error, use the GitHub REST API with `gh auth token`. **Do not merge.** Post the PR URL and stop.

## 8. Writing rules

- Use "terms" for hypotheses (`holds_on`, `supplies_terms`, `Receipt`). Never write "admission", "presupposition", "known condition", "first principles" or "transcendental" in new prose.
- Do not use: proves, guarantees, mathematically verifies, fundamentally, true intelligence, impossible, universal, flawless, perfectly, clearly, obviously, simply, merely, weaponized.
- A green `lake build` shows that the statements elaborate on their stated terms. It is not a claim about physics or about any paper beyond those statements.
````

---

## Claim hygiene summary

1. **Supports:** A prompt that tells Grok to cover all 24 DAG sections in small `Aleph` files, give every one of the 807 file nodes a disposition, and archive superseded AnomalonCosmos files without breaking live imports. It ends at a PR without a merge.
2. **Does not support:** Any built module beyond the first ten, any archive move, or that every section can be restated in Lean core without Mathlib.
3. **Narrowest defensible claim:** The counts in the prompt (24 sections, 807 file nodes, folder sizes, audit counts) were read from the DAG JSON and the local folders when this prompt was written.
4. **Next test needed:** Run the prompt, then check `LEDGER.tsv` coverage and the post-archive `lake build` exit codes in the PR.
