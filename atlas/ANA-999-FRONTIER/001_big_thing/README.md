# БОЛЬШАЯ ШТУКА — Lift. Forget.

An Aleph Construction of the Monster: partial construction with exact
boundary. **AuthorityEffect: None.** The Monster construction is not
declared complete; the selection obstruction is stated in
`BOLSHAYA_SHTUKA.md` §11.

| File | Contents |
|---|---|
| `BOLSHAYA_SHTUKA.md` | The paper and the exactly-one accompanying report (assignment §14 items 1–10 in §13) |
| `AlephMonster/` | Standalone core-only Lean 4 project (v4.35.0, no Mathlib): price of admission, lift/forget countermodels, scalar-line Euler transport, rival algebras, moonshine projection loss. 410 theorems in 13 modules (381 active + 29 retired legacy LiftForget/RoundTrip/Scalars, compiled with retirement banners; see `AlephMonster/MIGRATION_LEDGER.md`), complete `#print axioms` audit in `AlephMonster/Audit.lean` (every theorem exactly once), receipt in `AlephMonster/BUILD_RECEIPT.txt` (compiled vs uncompiled modules separated) |
| `finite_witness.py` | Exact integer/`Fraction` controls, 44/44 PASS (`controls_receipt.txt`) |
| `ROUND_TRIP_CONTRACT.md` | Typed F/U audit, spin-factor rivals and completion gate |
| `round_trip_controls.py` | Exact finite map, chain, demand and spin-factor controls |
| `claim_ledger.tsv` | 57-row claim/commitment ledger; relationship vs verification status separate |
| `lean/FiniteFrobenius.lean` | Init-only `F_9` semilinear countermodel. Outside the AlephMonster lake project. |
| `lean/SymmetryRefinement.lean` | Init-only strict stabilizer step on three points. Outside the AlephMonster lake project. |
| `docs/RESOURCE_ACCOUNTING.md` | Recovery, selection, and descent kept apart |
| `docs/FUSION_AND_DESCENT.md` | Investigation notes. Not a selection theorem |

Run the checks:

```sh
(cd AlephMonster && lake build)        # Lean 4.35.0 via lean-toolchain
python3 round_trip_controls.py
python3 finite_witness.py              # exact controls, exit 0 = pass
```

Lean receipt: clean `lake build` under Lean 4.35.0 (pinned
toolchain) over the complete retained estate including retired
legacy modules; 4.33.0 compatibility stated in
`AlephMonster/BUILD_RECEIPT.txt` only where actually run.
Canonical report: `ALEPH_LIFT_FORGET_REPORT.md` in this directory
(the copy inside `AlephMonster/` is a pointer banner).

Poster: Jeremy's poem poster PNG (1122×1402, sha256
`9387dbad0c01303570ce95d8b161e67d6c0ec62a4583c25c071d9b5ec4b74746`) is
not in this commit — snapshot push is UTF-8-only; see the fence in
`BOLSHAYA_SHTUKA.md` title block.
