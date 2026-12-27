# ANA-053 Rewriting Consolidation — Deletion Ledger

**AuthorityEffect:** None.
**Base:** live main `dcf97bc1703a846237c51de9a7107deaf392af33`.
**Rule:** delete a listed path only if its blob at the landing head still
equals the base blob below (abort-if-differ). Deletions are ledgered here,
never executed by this pass; the PR must not merge until they are applied.

## Ledgered for deletion (1)

| Path | Base blob SHA | Survivor |
|---|---|---|
| `atlas/ANA-053-SYMBOLGAME/lean/GrammarRewriting.lean` | `346757c6c9285f0baf6606878b46fc84b82d02fb` | `atlas/ANA-053-SYMBOLGAME/lean/Rewriting.lean` — body byte-identical transfer; all 90 top-level declarations (+1 private def, 2 `#guard` checks, 7 trailing `#print axioms`) covered exactly once. See `COVERAGE_LEDGER.md`. |

## Held — NOT ledgered (3, all of `lean/rewriting/`)

| Path | Base blob SHA | Reason held |
|---|---|---|
| `atlas/ANA-053-SYMBOLGAME/lean/rewriting/README.md` | `bb9a2ca283deff67c785af4bae364c19a21b93d9` | Prose specification (architecture role, boundary-wire format, typed-contract index). Contains no Lean declarations; its content is not reproduced by the consolidated Lean file and is only catalogued in `paper.md` §3. Deleting it would lose the specification. |
| `atlas/ANA-053-SYMBOLGAME/lean/rewriting/rewriting_strategies_pfp_wire.md` | `85568dc9ae3e51bd27463033a1d1356e2e6e3fdd` | Master PFP rewriting specification, incl. the 13-gate verification matrix (§4) which has **no** Lean counterpart. Not covered by the consolidation; retained as specification. |
| `atlas/ANA-053-SYMBOLGAME/lean/rewriting/rewriting_types.yaml` | `ebc7758e025191f373b1e19b781e0175452f0301` | Typed-contract catalogue (roles, partition rules, wire profile, validated example receipt with SHA-256 fixture). A data/contract artifact, not Lean; retained. |
