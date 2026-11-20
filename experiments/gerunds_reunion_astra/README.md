# Reunion after unequal durations

A and B see the same cue and must act before they can ask Bob what he knows. Their clocks, calibration records, and prior agreement determine which predictions they can justify. The [paper](paper.md) follows the encounter from a two-hour film of forty ship years to a decision whose success depends on when a signal reaches Bob.

| To examine | Start here |
| --- | --- |
| The argument, examples, and open questions | [Manuscript](paper.md) · [Claim ledger](paper_claim_ledger.md) · [Change log](paper_change_log.md) |
| What A and B can check before commitment | [Worked derivations](docs/derivations.md#the-living-decision) · [Interactive reader notebook](jupyter_notebooks/reunion.ipynb) |
| The finite numbers | [Python replay](code/python/replay.py) · [Rust controls](code/rust/tests/README.md) |
| Which statements have formal checks | [Lean modules and axiom scope](lean4/README.md) · [Scoped PowerShell commands](scripts/README.md) |
| The two encounter schedules, open obligations, and original records | [Encounter register](docs/encounter_register.md) · [Source guide](docs/README.md) · [Evidence and receipts](docs/evidence/README.md) |

## Reproduce the worked examples

From this folder with Python 3.11 or later, run the following two standard-library commands.

```text
python code/python/replay.py
python tools/check_paper.py
```

The first calculates the clock readings, exposure collisions, common-branch and cue-dependent payoffs, and lamp rows. The second checks the claim register and the current source and receipt digests. Add `--claims-json` to the second command for a machine-readable copy of the Markdown ledger. The [replay guide](scripts/README.md) identifies the original Lean and Rust commands and their stored results.

The [decision-review controls](scripts/README.md#decision-review-controls) test the general interlock, affine calibration, camera sampling, minimax comparison, and refusal-permitting agreement.
