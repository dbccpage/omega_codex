# The Alpha Engine

`AuthorityEffect: None.` Paper 6 of the Genesis series: a replayable
harness that separates **proposal**, **evaluation**, and
**authorization**, using only the sealed derivation's own events,
observations, candidate grammar, and refusal discipline.

Read [paper.md](paper.md) and [paper_claim_ledger.md](paper_claim_ledger.md).
The orientation pin is [SOURCE_PIN.json](SOURCE_PIN.json) (19L57G1
`9b1395904259e38fe3cfb48489f396b00d406ff0`, same as Paper 1).

This directory does not amend the sealed repository. The Python and Lean
here are an independent small kernel, not a proved equivalent of
`code/derivation/`.

The short definition is [DEFINITION.md](DEFINITION.md). The earlier
section skeleton is [OUTLINE.md](OUTLINE.md); where it disagrees with
`paper.md`, the paper and the claim ledger govern. The consolidated
review of this directory and its sibling is
[../README.md](../README.md).

## Reproduce

```text
python verify.py
python verify.py --regen
python verify.py --lake lake
```

Python 3.11+. Standard library only. Lean 4.33.0 optional via `--lake`.
`verify.py` compares demonstration bytes to
`evidence/alpha_engine_receipt.json` and writes that file only on
`--regen`. The committed `evidence/` tree was removed on 2026-11-19, so
a default run fails closed until a deliberate `--regen`. The crate copy
of the demonstration receipt remains at
`omega_engine/crates_rs/alpha_engine/src/receipts/alpha_engine_receipt.json`.

A pass is a local receipt for this directory. It is not a pass of
19L57G1's twelve gate families, and not a proof of an unverified
mathematical payload.

## What this engine will not do

It will not certify that reality runs on it, invent object-language
demands, auto-apply a unique minimum, restart from a bare difference,
or treat a language-model ranking as a cost measure. Those lines stop
in the paper, Section 6.
