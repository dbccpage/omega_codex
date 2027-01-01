# ANA-053-SYMBOLGAME Rewriting Consolidation — Report

**Base:** live main `dcf97bc1703a846237c51de9a7107deaf392af33` ("ANA-057 v0.8.2 … (#1735)"), re-pinned at pass start. Nothing pushed; parent assembles one PR.

**Staged path:** `~/workspace/ana053_rewriting/stage/`
**File list (3):**
- `atlas/ANA-053-SYMBOLGAME/lean/Rewriting.lean` (new, consolidated owner)
- `atlas/ANA-053-SYMBOLGAME/paper.md` (updated: new §3)
- `atlas/ANA-053-SYMBOLGAME/COVERAGE_LEDGER.md` (new)
- `atlas/ANA-053-SYMBOLGAME/DELETION_LEDGER.md` (new) — 4 staged files total.

## Pin divergences

- Pin `2f48d033`: `lean/rewriting/` listing and blobs identical to live main (README blob `bb9a2ca2…` matches at both). No divergence in the source folder.
- `lean/Rewriting.lean` does **not** exist at pin `2f48d033` or at live main — Jeremy's govt-branch URL named a target that was never in-tree on any reachable ref. The consolidation therefore *creates* it. The `govt-classification-tier8` branch no longer resolves (confirmed again this pass).
- Pin `6fe70d1f` (paper.md): paper at live main is the v0.0.0.1 scaffolding stub (950 B, blob `beb588c8…`); its §2 claim "no mathematical claims authored yet" was already stale relative to `lean/` content before this pass.

## Census

**`lean/rewriting/` (source folder): 3 files, 0 Lean declarations.**
`README.md` (2,893 B), `rewriting_strategies_pfp_wire.md` (13,213 B),
`rewriting_types.yaml` (1,258 B) — all prose/YAML specification. The Lean
embodiment of the specified techniques lives in exactly one file:

**`lean/GrammarRewriting.lean`** (43,444 B, 886 lines, blob `346757c6…`):
90 top-level declarations — 33 def, 31 theorem, 15 inductive, 10 structure,
1 abbrev — across namespaces `PFP.Rewriting` (79) and `SymbolGame.Grammar`
(11), plus sections Future / TypedDescent / GenesisWire, 1 private def,
2 `#guard` checks, 7 trailing `#print axioms`. Full declaration list is in
the staged file header catalogue and `COVERAGE_LEDGER.md`.

**Rest of ANA-053 `lean/`:** `SymbolGame.lean`, `Supplement.lean`,
`PFP.lean`, `OmegaEngine.lean`, `DiscreteCochainRetractionAndInvolutions.lean`,
`PFP016FutureFaithfulness.lean`, `PFP016Replay.lean`, `PFPCompressionReview.md`,
`pfp/` (merged envelope artifacts incl. 2.1 MB `mergedlean.lean`; folder deleted 2027-01-01 on owner decision — no build dependency, blobs retained in git history at `9a75d93d`),
`prompts/` (templates). Repo search: no `PFP.Rewriting` namespace, no
`SemiThue`, no Newman/confluence declarations outside `GrammarRewriting.lean`
(`newman` hits only the spec docs and the top-level `rewriting/README.md`).
No module imports `GrammarRewriting` anywhere in the repo.

**Wider estate (`fm/lean`):** generic rewriting owners exist —
`Math/Computation/Rewriting.lean`, `WordRewriting.lean`,
`TuringRewriting.lean`, `Math/Computability/FiniteCompiler/Rewriting.lean`,
`Math/Computability/ConfluenceFlip.lean` — generic word/term rewriting,
statement-level distinct from the PFP prompt-rewriting techniques; cited in
paper §3.2, not moved. No `fm/lean` owner of the PFP techniques found.

## Consolidation

`lean/Rewriting.lean` = `import Std` + consolidation header + the
**byte-identical body** of `GrammarRewriting.lean` (programmatically
verified exact string equality of the body). Single-owner transfer: all 90
declarations appear exactly once, statements and proofs unchanged; no
duplicate-with-owner cases arose (no second source stated any technique);
no declaration was excluded. Nothing in the source carried
`sorry`/`axiom`/`admit` declarations (token scan clean), so nothing needed
fencing at declaration level — but see the choice fence below.

## Verification receipts

Toolchain: Lean **v4.35.0** (`~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean`),
standalone file compilation (no lakefile exists in `atlas/ANA-053-SYMBOLGAME/lean/`;
atlas staging convention). Scope label: *standalone single-file check, not a
lake/exact-tree build.*

- Source `GrammarRewriting.lean`: `lean` exit 0.
- Consolidated `Rewriting.lean`: `lean` exit 0 (identical diagnostics).
- Axiom audit (audit copy = staged file + `#print axioms` for all 31
  theorems, run on v4.35.0): **no `sorryAx` anywhere.**
  - No axioms (13): `Path.append`, `boundaryRepair`, `cancel`,
    `future_of_stable`, `future_stable`, `newman`, `noCollision`,
    `nonDescent_iff`, `outside`, `path_preserves_future`,
    `refusal_separates`, `replayNecessary`, `section_injective`.
  - `[propext]` (15): `flat`, `forcedLift`, `texts`, `lossless`,
    `leadingZero`, `composite`, `missingRefuses`, `pass`,
    `Grammar.strip_sound`, `supply_preserves_state`,
    `admitDatum_dedup_idempotent`, `admitDatum_occurrence_grows`,
    `unadmitted_form_refused`, `sealGenesis_blocks_unsatisfied`,
    `sealGenesis_ok_of_sat`.
  - `[propext, Quot.sound]` (1): `quiescent`.
  - `[propext, Classical.choice, Quot.sound]` (2):
    `diagonal_refused_under_irreflexive`, `Grammar.suffixes_sound` —
    **pre-existing source footprints, fenced in paper §3; the consolidated
    module is not choice-free and is not represented as such.**

## Paper changes

`paper.md`: §§1–2 preserved verbatim (their claims remain true of the
scaffolding). New §3 states the consolidated state, a 12-row technique
catalogue (T1–T12) matching the consolidated file declaration-for-declaration,
the axiom-audit summary with the two choice-carrying theorems named, and
§3.2 fences: the spec's 13-gate Woland matrix has no Lean counterpart (Lean
`Gate` is 8-stage); the S(n)/MSS-N companion strategy files do not exist
in-tree (dangling links in the spec); the YAML contracts are not a Lean
translation source; `fm/lean` generic owners named and distinguished;
`paper_claim_ledger.md` explicitly not promoted (still its initial
scaffolding row, wrong-prefix ID `ANA051-C01` and all — untouched by this
pass, flagged here).

## Deletions

Ledgered (1): `lean/GrammarRewriting.lean` → survivor `lean/Rewriting.lean`,
abort-if-differ blob in `DELETION_LEDGER.md`. PR must not merge until applied.
Held (3): all of `lean/rewriting/` — prose/YAML specifications whose content
the Lean file does not reproduce (notably the 13-gate matrix); reasons per
file in the ledger.

## Residuals

- `paper_claim_ledger.md` still a stub with a mis-prefixed placeholder claim;
  populating it from §3's catalogue is a natural follow-up, not done here.
- `paper_change_log.md` not edited (kept this pass to the commissioned
  targets); the consolidation is documented in the staged ledgers instead.
- The dangling S(n)/MSS-N companion links in the spec/README remain as-is;
  fixing the spec prose was outside the commissioned targets.
