# Symmetric groups and minimal symbol systems

Historical sources for the S(n) presentations, demand accounting, typed recovery and their counterexamples. The [Genesis monograph](../paper/paper.md#recovery) is the unified manuscript.

[Lean](lean4/) · [Finite Python checks](code/sn_mssn_checks.py) · [Grammars](code/grammar/) · [Claim ledger](../paper/paper_claim_ledger.md) · [Reproduce the edition](../docs/replay.md).

From this folder, change to the code directory and run the standalone checks.
The manuscript checks read the current monograph and claim ledger.

```console
cd code
python -B -m pytest tests -q
```

The original [package instructions](https://github.com/dbccpage/omega_codex/blob/290860dae46550b83032aef2add49f019ffae328/atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/README.md) and [earlier standalone file tree](https://github.com/dbccpage/omega_codex/tree/e33b3c371d450b0a211cba376fe6a7d82ce55dca/atlas/archive/020_symmetric_groups_and_minimal_symbol_systems) identify the historical inputs for its publication and integrity commands.

The [six-prompt witness-transport supplement](../../../../education/002_sn/docs/mirror_witnesses_20261204/README.md) connects the retained fibre-descent results to new finite checks and a self-contained Lean module in the education strand. It records the exact prompts, model replies and the terms needed for transporting a local receipt.
