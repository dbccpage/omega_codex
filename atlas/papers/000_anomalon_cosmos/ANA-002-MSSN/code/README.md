# MSS-N Code & Verification

**AuthorityEffect:** None.

| File | Purpose |
| :--- | :--- |
| [`check_mssn.py`](check_mssn.py) | Replays [`../grammar/mssn_conformance_cases.json`](../../ANA-051-PFP-SYMGAME/grammar/ANA-002-MSSN/mssn_conformance_cases.json) against [`../grammar/mssn.ebnf`](../../ANA-051-PFP-SYMGAME/grammar/ANA-002-MSSN/mssn.ebnf) across its 22 public starts; exit 0 on PASS. `verify-strand 010` runs it. |
| [`mssn_codec.py`](mssn_codec.py) | Parse all 22 grammar starts and serialize checked ASTs; `verify-strand 010` round-trips a word through it. |
| [`mssn_extended_codec.py`](mssn_extended_codec.py) | Explicit old-alphabet inclusion and a noninjective substitution retraction, with ideal information-rate calculations. |
| [`tests/test_mssn_codec.py`](tests/test_mssn_codec.py) | Codec and conformance tests. |

The shared S(n) Python models and the curriculum runner live once, in
[`../../../ANA-001-SN/education/code/`](../../../ANA-001-SN/education/code/README.md). The byte-identical copies
that used to sit here were removed on 2026-10-06.

```bash
py -3.12 atlas/papers/000_anomalon_cosmos/ANA-002-MSSN/education/code/check_mssn.py
py -3.12 -m pytest atlas/papers/000_anomalon_cosmos/ANA-002-MSSN/education/code/tests/test_mssn_codec.py
```

`serialize_mssn` checks the public-profile AST by reparsing its exact output.
Individual `to_wire` methods only render fields. The finite Unicode profile
accepts its eight declared tokens, including the exact ZWJ sequence in `👩‍💻`;
ASCII digit productions reject Unicode digit lookalikes. Numeric decoding,
resource limits and semantic interpretation remain separate from this codec.
