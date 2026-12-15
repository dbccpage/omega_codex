# Grammar

**AuthorityEffect:** None.

`genesis.ebnf` is written in the EBNF subset of
[`check_grammars.py`](../../../../atlas/papers/000_genesis/code/grammar/check_grammars.py):
`=`, `;`, `,`, `|`, `{ }`, `[ ]`, `( )`, `(* *)` comments and double-quoted
terminals; lowercase rule names; exact full-length matching with no whitespace
skipping; no nullable repetition. Its master start is `genesis_statement`; the
cases in `genesis_conformance_cases.json` name their start, and
[`../code/check_genesis.py`](primitives__code__check_genesis.py) replays them.

The regime before the first admission event is described by
[`../../../001_pregenesis/grammar/pre_genesis.ebnf`](../../../001_pregenesis/grammar/pre_genesis.ebnf).

```bash
py -3.12 education/004_u1_genesis/primitives/code/check_genesis.py
```
