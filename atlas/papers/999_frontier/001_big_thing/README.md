# БОЛЬШАЯ ШТУКА — Lift. Forget.

An Aleph Construction of the Monster: partial construction with exact
boundary. **AuthorityEffect: None.** The Monster construction is not
declared complete; the selection obstruction is stated in
`BOLSHAYA_SHTUKA.md` §11.

| File | Contents |
|---|---|
| `BOLSHAYA_SHTUKA.md` | The paper and the exactly-one accompanying report (assignment §14 items 1–10 in §13) |
| `AlephMonster/` | Standalone core-only Lean 4 project (v4.35.0, no Mathlib): price of admission, lift/forget countermodels, scalar-line Euler transport, rival algebras, moonshine projection loss. historical receipt: 54 theorems, `#print axioms` audit in `AlephMonster/Audit.lean`, receipt in `AlephMonster/BUILD_RECEIPT.txt` |
| `finite_witness.py` | Exact integer/`Fraction` controls, 44/44 PASS (`controls_receipt.txt`) |
| `ROUND_TRIP_CONTRACT.md` | Typed F/U audit, spin-factor rivals and completion gate |
| `round_trip_controls.py` | Exact finite map, chain, demand and spin-factor controls |
| `claim_ledger.tsv` | 48-row claim/commitment ledger; relationship vs verification status separate |

Run the checks:

```sh
(cd AlephMonster && lake build)        # Lean 4.35.0 via lean-toolchain
python3 round_trip_controls.py
python3 finite_witness.py              # exact controls, exit 0 = pass
```

Historical Lean receipt predates RoundTrip.lean. New source is compile-pending; rerun Lake before claiming kernel verification.

Poster: Jeremy's poem poster PNG (1122×1402, sha256
`9387dbad0c01303570ce95d8b161e67d6c0ec62a4583c25c071d9b5ec4b74746`) is
not in this commit — snapshot push is UTF-8-only; see the fence in
`BOLSHAYA_SHTUKA.md` title block.
