# Omega Codex Eschaton education

AuthorityEffect: None.

Follow a mark from the recorded Pre-Genesis trials through finite presentations
and on to the structures specified by MSS-N. Each strand keeps its own examples,
grammar, and evidence. The [Eschaton manuscript](../../atlas/archive/000_genesis/paper/paper.md)
connects the arguments and gives the terms for each result.

| Strand | Start here | In the manuscript |
| --- | --- | --- |
| [Pre-Genesis](pregenesis/README.md) | [Trial record](pregenesis/02_trial_record.md) and [curriculum](pregenesis/curriculum/README.md) | [Before the first mark](../../atlas/archive/000_genesis/paper/paper.md#mark-and-terms) |
| [S(n) presentations](symmetric_groups/README.md) | [Reading guide](symmetric_groups/reading_guide.md) and [levels](symmetric_groups/levels/README.md) | [Stages and accounting](../../atlas/archive/000_genesis/paper/paper.md#stages) and [Lifts, words and decoders](../../atlas/archive/000_genesis/paper/paper.md#recovery) |
| [Minimal Symbol Systems](minimal_symbol_systems/README.md) | [Reading guide](minimal_symbol_systems/reading_guide.md) and [levels](minimal_symbol_systems/levels/README.md) | [MSS grammar starts](../../atlas/archive/000_genesis/paper/paper.md#grammar) |

Start with the [first-mark exercise](../0_start_here/toys/01_the_first_mark.md)
for a hands-on introduction. Continue with [Genesis primitives](../4_genesis_primitives/README.md)
and the [maintained Eschaton lessons](../4_genesis_primitives/omega_codex_eschaton/README.md).
Those lessons cite the [maintained Lean modules](../../lean4/OmegaCodexEschaton/README.md)
and their scoped replay commands.

The three grammar checkers share the
[archive's EBNF recognizer](../../atlas/archive/000_genesis/000_pregenesis_mssn/code/grammar/check_grammars.py).
Run these commands from the repository root to check the declared grammar cases.

```sh
python education/000_eschaton/pregenesis/code/check_pre_genesis.py
python education/000_eschaton/symmetric_groups/code/check_sn.py
python education/000_eschaton/minimal_symbol_systems/code/check_mssn.py
```

The three strands came from the numbered folders in the
[pre-move education tree](https://github.com/dbccpage/omega_codex/tree/8fde2d2793a6e77f1d27480f93fa16d904efc966/education).
The [original import manifest](../IMPORT_PROVENANCE.json) records the historical
paths, source revisions, and digests.
