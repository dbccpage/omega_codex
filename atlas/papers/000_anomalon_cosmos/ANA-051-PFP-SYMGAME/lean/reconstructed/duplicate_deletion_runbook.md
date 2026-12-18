# Deletion runbook — PR #1508 parallel reconstructed modules (R1 receipt)

AuthorityEffect: None. Nothing in this slice was pushed or deleted.
Execution is Jeremy's. This receipt supersedes the `fb9ea955` version of
this runbook; the deletion set and orphan blob SHAs are unchanged, the
verified head has moved.

## Verified state (2026-12-18, sequential throttled connector reads, no 429)

- Repo `dbccpage/omega_codex`, PR #1508 open, unmerged, not draft.
- Head `muse/ana-051-complete-reconstruction` =
  `bd621d9fe3023727d64cddd5208737766ae5583d`.
- Base `main` = `a66b2e00f3e252de85020cac790e306e21fe9eae`
  (the `refs/heads/main` listing was byte-identical to the base-SHA
  listing at check time).
- `lean/` directory listings: head 36 entries, base 30 entries.
  Branch-only names are exactly the five orphans below plus
  `reconstructed/`. No base name is missing at head. Among common
  names, only `PFPCompressionReview.md` differs in blob.
- PR file list (21 files): each orphan has status `added` — i.e. none
  of the five exists on base `main`. Deleting them on the branch
  therefore removes no historical file and leaves no deletion in the
  PR diff vs main. No empty substitutes are to be created.

## Delete exactly these 5 files

All under `atlas/papers/000_anomalon_cosmos/ANA-051-PFP-SYMGAME/lean/`:

```text
66a42fb48241212f981b43b75680df73dce400f1  DiscreteStructures.lean   (6,680 B)
c572352f7d9b9c07d004c1134db82c5f8d7c21bf  Examples.lean             (1,536 B)
6bc226ec91e00b86243d0bb66819e89f6a6df1ed  Frontier.lean             (3,392 B)
63bd77b8cea29c754b7d5c5741c4565d49a800bf  NormalForms.lean          (5,313 B)
07ef943efda43239e410615c38de7dae24f5dfb2  ProjectionFidelity.lean   (7,770 B)
```

Each blob SHA was read from the head directory listing and recomputed
locally from the fetched body (`git hash-object` semantics); both agree,
and sizes agree. Abort if any differs at execution time.

Canonical counterparts at the same basenames under `lean/reconstructed/`
(head listing; each byte-identical to the local
`~/workspace/final_repair_1508/stage/.../lean/reconstructed/` copy):

```text
1382f10577aa3c4bd6f5b3de3b8513a0b9c7fa00  reconstructed/DiscreteStructures.lean   (11,434 B)
c9e42dd1bd51622a5f29d863848a63968dce01d1  reconstructed/Examples.lean              (6,732 B)
ac157a32eca67e1f7132ba67c973665cbcf45faf  reconstructed/Frontier.lean             (14,027 B)
e7409dde703a908a830b787657918e7f89b3aea2  reconstructed/NormalForms.lean           (6,927 B)
42916d167049d91a472b8b61f1247d80caccefb5  reconstructed/ProjectionFidelity.lean   (13,424 B)
```

Do NOT delete anything else: in particular not
`lean/{SymbolGame,GrammarRewriting,OmegaEngine,PFP}.lean` (restored
historical originals), `lean/PFPCompressionReview.md`,
`lean/DiscreteCochainRetractionAndInvolutions.lean`, `lean/Supplement.lean`,
any `lean/PFP0*.lean`, `lean/normal_forms/` (incl. its historical
`NormalForms.lean` — a different file from the orphan above), `lean/pfp/`,
or anything under `lean/reconstructed/`.

## No unique math (declaration-name census, orphan vs reconstructed namesake)

Method: named declarations (`theorem|lemma|def|structure|class|inductive|
abbrev|instance|axiom|opaque`, with common modifiers) extracted from the
fetched orphan bodies and from the stage reconstructed copies (proven
byte-identical to head above). Name match is a census, not a statement
equivalence proof; the exceptions below were read directly.

```text
DiscreteStructures  orphan 34 names, reconstructed 53, orphan-only: none
Examples            orphan  0 names (21 anonymous examples), reconstructed 1
Frontier            orphan  8 names, reconstructed 34, orphan-only: NewmanUnweighted
NormalForms         orphan 31 names, reconstructed 35, orphan-only: none
ProjectionFidelity  orphan 31 names, reconstructed 44, orphan-only: none
```

Exceptions, read in source:

- `Frontier.NewmanUnweighted` is not lost: its body is verbatim the
  reconstructed `MalformedNewmanUnweighted`, retained there with its
  refutation (`malformed_newman_false`) and replaced by the proved
  well-founded `NewmanWF`/`newmanWF_proved`.
- `Retraction` (DiscreteStructures, NormalForms) changes kind
  `structure` → `abbrev`: the orphan structure's fields
  (`up`, `down`, `retract_id`) are exactly `TotalRetraction`'s fields in
  reconstructed DiscreteStructures, and `Retraction` is kept as a legacy
  alias (`abbrev Retraction := TotalRetraction`, NormalForms aliasing
  `Ana051.Discrete.TotalRetraction`). Same definition, single owner.
- `Examples`: the orphan's 21 examples are standalone arithmetic mirrors
  (`rfl`/`decide` on literals, no kernel definitions exercised) and are
  not verbatim in the reconstructed file, whose header states they were
  intentionally removed and replaced by 29 examples exercising actual
  kernel definitions. No named declaration is lost; the removed content
  is trivial literal arithmetic, superseded by design.
- Namespaces match per pair (`Ana051.Discrete`, `Ana051.Examples`,
  `Ana051.Frontier`, `Ana051.NormalForms`, `Ana051`). Orphans have no
  imports and no `sorry`/`admit`.

## Downstream imports

- `search_code` on `dbccpage/omega_codex` for
  `"import DiscreteStructures" OR "import Examples" OR "import Frontier"
  OR "import NormalForms" OR "import ProjectionFidelity"` returned
  `total_count: 0`, `incomplete_results: false`. Scope fence: GitHub code
  search indexes the default branch, so this establishes zero importers
  on `main`, not on the PR branch.
- On the branch, the only known bare importers of these names are inside
  `lean/reconstructed/` itself (`Examples→Frontier`,
  `Frontier→ProjectionFidelity,NormalForms`,
  `NormalForms→DiscreteStructures`, plus `OmegaEngine`/`SymbolGame→
  DiscreteStructures`), which bind to reconstructed siblings when the
  import root is `reconstructed/` only. A repo-wide grep at the landing
  head is still owed before pushing the deletion (command below).

## Blocker (exact)

This slice was instructed not to push or delete, so no deletion was
attempted. Correction to earlier wording: the connector's live catalog
does expose `delete_file` (write tool, `call-tool`, fresh approval per
call). It is not a safe substitute here: its schema is
`owner/repo/path/message/branch` with **no expected-blob-SHA field**, so
it cannot abort-if-SHA-differs, and five calls would land five separate
commits with intermediate states instead of one atomic deletion commit.
Execution therefore remains Jeremy's in a real checkout (preferred), or
a separately approved `delete_file` sequence with head re-verified
immediately before each call. Merge remains Jeremy's.

## Commands (local checkout, abort-if-SHA-differ)

```sh
set -eu
git fetch origin muse/ana-051-complete-reconstruction main
git checkout muse/ana-051-complete-reconstruction
test "$(git rev-parse HEAD)" = "bd621d9fe3023727d64cddd5208737766ae5583d" \
  || { echo "ABORT: head moved, re-run receipt checks"; exit 1; }
test -z "$(git status --porcelain)" \
  || { echo "ABORT: dirty tree"; exit 1; }

cd atlas/papers/000_anomalon_cosmos/ANA-051-PFP-SYMGAME/lean
# abort if any orphan blob differs from the receipt
check() { # file expected_sha
  actual=$(git ls-tree HEAD -- "$1" | awk '{print $3}')
  test "$actual" = "$2" || { echo "ABORT: $1 blob $actual != $2"; exit 1; }
}
check DiscreteStructures.lean 66a42fb48241212f981b43b75680df73dce400f1
check Examples.lean           c572352f7d9b9c07d004c1134db82c5f8d7c21bf
check Frontier.lean           6bc226ec91e00b86243d0bb66819e89f6a6df1ed
check NormalForms.lean        63bd77b8cea29c754b7d5c5741c4565d49a800bf
check ProjectionFidelity.lean 07ef943efda43239e410615c38de7dae24f5dfb2
# abort if any orphan exists on base main (historical file: do not delete)
for f in DiscreteStructures.lean Examples.lean Frontier.lean \
         NormalForms.lean ProjectionFidelity.lean; do
  if git cat-file -e "origin/main:atlas/papers/000_anomalon_cosmos/ANA-051-PFP-SYMGAME/lean/$f" 2>/dev/null; then
    echo "ABORT: $f exists on main"; exit 1
  fi
done

git rm DiscreteStructures.lean Examples.lean Frontier.lean \
  NormalForms.lean ProjectionFidelity.lean
git status --short   # exactly 5 deletions, nothing else
```

## Post-deletion verification (before pushing)

1. PR diff in `lean/` is exactly: `PFPCompressionReview.md` modified +
   `reconstructed/` added (11 `.lean` incl. `RecoveredMechanisms.lean` +
   `declaration_inventory.tsv` + `sorry_draft_ledger.tsv` +
   `mechanism_grouping.tsv` + `census.py` + `census.md` + this
   runbook). Census check: `python3 census.py --check` in
   `reconstructed/` must pass before and after the deletion. No
   deletions vs main, no other modifications:
   `git diff origin/main --stat -- atlas/papers/000_anomalon_cosmos/ANA-051-PFP-SYMGAME/lean`
2. Repo-wide importer grep (expected: only `lean/reconstructed/`
   internal bare imports):
   `git grep -n -E '^import (DiscreteStructures|Examples|Frontier|NormalForms|ProjectionFidelity)$' -- '*.lean'`
3. Reconstructed kernel still compiles integrated, root at
   `reconstructed/` only (never put both `lean/` and `reconstructed/`
   on `LEAN_PATH` — bare imports would be ambiguous; see the
   import-root fence in `../PFPCompressionReview.md`):

   ```sh
   cd atlas/papers/000_anomalon_cosmos/ANA-051-PFP-SYMGAME/lean/reconstructed
   export PATH="$HOME/.elan/bin:$PATH"
   rm -f *.olean
   for f in DiscreteStructures PFP Recovered RecoveredMechanisms SymbolGame \
            NormalForms GrammarRewriting ProjectionFidelity OmegaEngine \
            Frontier Examples; do
     LEAN_PATH=. elan run leanprover/lean4:v4.33.0 lean -o $f.olean $f.lean || break
   done
   rm -f *.olean   # do not commit oleans
   ```

4. Commit as a single deletion commit on the PR branch, e.g.
   `ANA-051: delete parallel unrepaired lean/ modules (canonical: lean/reconstructed/)`,
   push, confirm the PR file list matches step 1. Merge remains Jeremy's.

## If head has moved

Recompute branch-minus-base for `lean/` and re-run the census. The
deletion set is valid only if it is still exactly the five files above
with the blob SHAs above, still absent from base, with reconstructed
counterparts still present; any new branch-only file or changed orphan
blob needs its own canonical-owner determination before deletion.
