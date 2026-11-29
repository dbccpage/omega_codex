# Grammar

**AuthorityEffect:** None.

`mssn.ebnf` is written in the EBNF subset of
[`check_grammars.py`](../../../../atlas/archive/000_eschaton/sources/pregenesis_and_mss/code/grammar/check_grammars.py):
`=`, `;`, `,`, `|`, `{ }`, `[ ]`, `( )`, `(* *)` comments and double-quoted
terminals; lowercase rule names; exact full-length matching with no whitespace
skipping; no nullable repetition.

There is no default start. Each case in `mssn_conformance_cases.json` names its
public start, and [`../code/check_mssn.py`](../code/check_mssn.py) replays the
cases across the 22 public starts.

```bash
py -3.12 education/000_eschaton/minimal_symbol_systems/code/check_mssn.py
```
