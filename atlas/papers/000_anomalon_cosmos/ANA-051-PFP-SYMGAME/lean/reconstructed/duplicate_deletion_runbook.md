# Deletion runbook — PR #1508 parallel reconstructed modules

AuthorityEffect: None. Execution is Jeremy's (connector cannot delete;
this needs a real checkout or GitHub UI). Branch
`muse/ana-051-complete-reconstruction`, verified head
`fb9ea9558735b9be031d0cbc341eb69f450cb399`. If head has moved, re-run the
pre-checks before deleting anything.

## Delete exactly these 5 files

```text
atlas/papers/000_anomalon_cosmos/ANA-051-PFP-SYMGAME/lean/DiscreteStructures.lean
atlas/papers/000_anomalon_cosmos/ANA-051-PFP-SYMGAME/lean/Examples.lean
atlas/papers/000_anomalon_cosmos/ANA-051-PFP-SYMGAME/lean/Frontier.lean
atlas/papers/000_anomalon_cosmos/ANA-051-PFP-SYMGAME/lean/NormalForms.lean
atlas/papers/000_anomalon_cosmos/ANA-051-PFP-SYMGAME/lean/ProjectionFidelity.lean
```

Expected blob SHAs at `fb9ea955` (abort if any differs — head moved or
content changed since verification):

```text
66a42fb48241212f981b43b75680df73dce400f1  DiscreteStructures.lean      (6,680 B)
c572352f7d9b9c07d004c1134db82c5f8d7c21bf  Examples.lean                (1,536 B)
6bc226ec91e00b86243d0bb66819e89f6a6df1ed  Frontier.lean                (3,392 B)
63bd77b8cea29c754b7d5c5741c4565d49a800bf  NormalForms.lean             (5,313 B)
07ef943efda43239e410615c38de7dae24f5dfb2  ProjectionFidelity.lean      (7,770 B)
```

These are the unrepaired first-push versions. Canonical replacements live at
the same basenames under `lean/reconstructed/` (repaired, supersets by decl
census; see `REPORT.md`). No other file is deleted. In particular do NOT
delete `lean/{SymbolGame,GrammarRewriting,OmegaEngine,PFP}.lean` (restored
historical originals, blob-identical to main), `lean/PFPCompressionReview.md`
(repair addendum), `lean/DiscreteCochainRetractionAndInvolutions.lean`,
`lean/Supplement.lean`, any `lean/PFP0*.lean`, `lean/normal_forms/` (incl.
its historical `NormalForms.lean` — different file from the orphan above),
`lean/pfp/`, or anything under `lean/reconstructed/`.

## Commands (local checkout)

```sh
git fetch origin muse/ana-051-complete-reconstruction
git checkout muse/ana-051-complete-reconstruction
git rev-parse HEAD   # expect fb9ea9558735b9be031d0cbc341eb69f450cb399

cd atlas/papers/000_anomalon_cosmos/ANA-051-PFP-SYMGAME/lean
# pre-check: orphan blobs match the table above
git ls-tree HEAD -- DiscreteStructures.lean Examples.lean Frontier.lean \
  NormalForms.lean ProjectionFidelity.lean
# pre-check: originals still blob-identical to main (expect no output)
git diff origin/main -- SymbolGame.lean GrammarRewriting.lean \
  OmegaEngine.lean PFP.lean DiscreteCochainRetractionAndInvolutions.lean \
  Supplement.lean PFP016Replay.lean normal_forms pfp

git rm DiscreteStructures.lean Examples.lean Frontier.lean \
  NormalForms.lean ProjectionFidelity.lean
git status --short   # exactly 5 deletions, nothing else
```

## Post-deletion verification

1. PR diff in `lean/` is now exactly: `PFPCompressionReview.md` modified +
   `reconstructed/` added (11 `.lean` incl. `RecoveredMechanisms.lean` +
   `declaration_inventory.tsv` + `sorry_draft_ledger.tsv` +
   `mechanism_grouping.tsv` + this runbook). No deletions vs main, no other modifications:
   `git diff origin/main --stat -- atlas/papers/000_anomalon_cosmos/ANA-051-PFP-SYMGAME/lean`
2. Reconstructed kernel still compiles integrated, root at `reconstructed/`
   only (bare imports must not bind to `lean/` originals — see REPORT.md
   import-root fence; never put both roots on `LEAN_PATH`):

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

3. Repo-wide grep for importers of the deleted names before pushing
   (expected: only `lean/reconstructed/` internal bare imports, which bind
   to reconstructed siblings under the root above; main code search found
   zero external importers):

   ```sh
   git grep -n -E '^import (DiscreteStructures|Examples|Frontier|NormalForms|ProjectionFidelity)$' -- '*.lean'
   ```

4. Commit as a single deletion commit on the PR branch, e.g.
   `ANA-051: delete parallel unrepaired lean/ modules (canonical: lean/reconstructed/)`,
   push, and confirm the PR file list matches step 1. Merge remains Jeremy's.

## If head has moved

Recompute branch-minus-base for `lean/` (base listing:
`~/workspace/ana051_repair/work_a/lean_dir_base.tsv`). The deletion set is
valid only if it is still exactly the five files above with the blob SHAs
above; any new branch-only file or changed orphan blob needs its own
canonical-owner determination before deletion.

Final-repair note (slice A): deletion set and blob SHAs unchanged; only
the reconstructed file list above grew (`RecoveredMechanisms.lean` final
repair). Connector deletion remains blocked — execution is Jeremy's in a
real checkout; nothing here was pushed or deleted by the agent.
