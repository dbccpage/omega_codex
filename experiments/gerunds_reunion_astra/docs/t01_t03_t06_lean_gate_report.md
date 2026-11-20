# Isolated Lean `4.33.0` Gate Report (`T01`, `T03`, `T06`)

**Generated receipt:** [t01_t03_t06_lean_gate_receipt.json](t01_t03_t06_lean_gate_receipt.json) (`generated_at_utc: 2026-11-19T22:37:08.7534371Z`)  
**Pinned commit (`origin/main`):** `c2459e8700cea40e0d9287dcf48fd0f267dbc50c`  
**Toolchain:** `Lake version 5.0.0-src+d8b1897 (Lean version 4.33.0)` (`x86_64-w64-windows-gnu`, commit `d8b18978322de05a8f3dba51ef03cf5461676c17`)  
**Isolation:** Read-only `git archive` export into `$env:TEMP\omega_lean_gate_ed4d95438402437b9f8376bc6eaff366`, deleted in `finally` (`temp_dir_exists_after: false`).

---

## 1. Run Summary

Prerequisite build (`lake build +WitnessedDifference.SequentialRetention +Reasoning.WalkHolonomy +WitnessedDifference.TsirelsonOperatorSOS +WitnessedDifference.ChshRepairFloor +WitnessedDifference.SignedBellReconstruction +WitnessedDifference.NoSignallingCore`): **exit `0`** (`78235.33 ms`, 16 jobs).

| Target | Variant | File | SHA-256 | Exit Code | `#print axioms` Count | Core-Only (`⊆ {propext, Quot.sound}`) |
| :--- | :--- | :--- | :--- | :---: | :---: | :---: |
| `T01` | verbatim | [T01_verbatim.lean](T01_verbatim.lean) | `3a0c4333f9ba412b22ecfad52d2ea09b7211895a912dc38a7c4c03b0647dcbc3` | `0` | `0` | Yes |
| `T01` | verified | [T01_verified.lean](T01_verified.lean) | `9d2a0a810454c784618241176e2135e4285c1c59ce40b3d4c8e98f048974e477` | `0` | `9` | Yes |
| `T03` | verbatim | [T03_verbatim.lean](T03_verbatim.lean) | `0bee9768d2b5e898992a4892772700418106b27150b772f10ed46fea4830a015` | `1` | `0` | — (compile error at line `59:6`) |
| `T03` | verified | [T03_verified.lean](T03_verified.lean) | `e4ae1986628802273cd4504e01ca050312eca183df5eb2fb111d1cedfe9ce29b` | `0` | `6` | Yes |
| `T06` | verbatim | [T06_verbatim.lean](T06_verbatim.lean) | `d383c98553531402b25af7eac17813eef7c75d6718ed2ff0103544a6f8f577f7` | `0` | `10` | Yes |
| `T06` | verified | [T06_verified.lean](T06_verified.lean) | `edca3aa2e5962922fd4cf69950f765e9175b52c790ed656b1ff3681885267d64` | `0` | `14` | Yes |

- `all_verbatim_passed`: `false` (specifically due to `T03_verbatim.lean:59:6`)
- `all_verified_passed`: `true`

---

## 2. Verbatim Diagnostics and Verified Additions

1. **`T03_verbatim.lean` failure (`line 59:6`) and `T03_verified.lean` repair:**
   - Verbatim error: `omega could not prove the goal: a possible counterexample may satisfy the constraints c ≥ 0, c + d ≤ -1 where c := p.tally, d := Int.ofNat (ticks (T.rate e) (T.k e))`.
   - Cause: In Lean `4.33.0`, `omega` treats `Int.ofNat (...)` as an opaque integer variable rather than a `Nat.cast` carrying `0 ≤ d`.
   - Repair in [T03_verified.lean](T03_verified.lean#L57-L60): added `have hd : (0 : Int) ≤ (ticks (T.rate e) (T.k e) : Int) := Int.natCast_nonneg _` and exposed `((ticks (T.rate e) (T.k e) : Nat) : Int)` before `omega`. [T03_verbatim.lean](T03_verbatim.lean#L58-L59) remains unmodified.

2. **`T06_verified.lean` cross-denominator extensions:**
   - Added `T06Review.cross_lowerL` (`4 * (D : Int) ≤ 5 * l1 pD l` for any `D : Nat`, `pD l : Nat → Int` with `∀ j, j < 16 → 20 * pD j = (D : Int) * p j` and `IsLocal D l`).
   - Added `T06Review.cross_exclusion` (`¬ IsLocal D l` for any `D : Nat` with `0 < D` and `∀ j, j < 16 → 20 * l j = (D : Int) * p j`).
   - Added `#print axioms` coverage for `tabScore` and `scaledAbs` alongside the 10 theorems printed in `T06_verbatim.lean` and the 2 cross-denominator theorems (`14` total).

---

## 3. Complete `#print axioms` Inventory (`29` Verified Theorems)

| Theorem | Axiom Dependencies |
| :--- | :--- |
| `T01.up_entry` | `[]` |
| `T01.old_ne_here` | `[]` |
| `T01.two_readings` | `[]` |
| `T01.ship_at` | `[propext]` |
| `T01.source_reference` | `[propext]` |
| `T01.substitution` | `[propext, Quot.sound]` |
| `T01.card_link` | `[propext]` |
| `T01.card_preserves` | `[propext]` |
| `T01.card_fails` | `[propext]` |
| `T03.subdivide` | `[]` |
| `T03.fwd_nonneg` | `[propext, Quot.sound]` |
| `T03.fwd_append` | `[]` |
| `T03.elapsed_join` | `[propext, Quot.sound]` |
| `T03.comparison_ticks` | `[propext, Quot.sound]` |
| `T03.demo_values` | `[propext, Quot.sound]` |
| `T06Review.bornCells` | `[propext, Quot.sound]` |
| `T06Review.cells` | `[]` |
| `T06Review.probFacts` | `[]` |
| `T06Review.ns` | `[propext, Quot.sound]` |
| `T06Review.tabScore` | `[]` |
| `T06Review.operatorScore` | `[propext, Quot.sound]` |
| `T06Review.upperL` | `[]` |
| `T06Review.upperZ` | `[]` |
| `T06Review.scaledAbs` | `[propext, Quot.sound]` |
| `T06Review.lowerL` | `[propext, Quot.sound]` |
| `T06Review.exclusion` | `[propext, Quot.sound]` |
| `T06Review.lowerZ` | `[propext, Quot.sound]` |
| `T06Review.cross_lowerL` | `[propext, Quot.sound]` |
| `T06Review.cross_exclusion` | `[propext, Quot.sound]` |

---

## 4. Claim Hygiene Summary

1. **What it supports:** Shows in an isolated Lean `4.33.0` build against `origin/main@c2459e87` that `T01_verbatim.lean` and `T06_verbatim.lean` exit `0`, `T03_verbatim.lean` exits `1` only on `Int.ofNat` opacity in `omega` at line `59:6`, and `T01_verified.lean`, `T03_verified.lean`, and `T06_verified.lean` all exit `0` (`all_verified_passed: true`) with all 29 theorem axiom footprints restricted to `{propext, Quot.sound}`.
2. **What it does not support:** Does not check Lean drafts from `T02`, `T04`, `T05`, `T07`, `T08`, or `T09`, does not merge experimental code into `lean4/` or `dag/`, and does not establish physical or experiential conclusions beyond the declared finite structures and Terms.
3. **The narrowest defensible claim:** Checked by `lake build` and `lake env lean` in an isolated `c2459e87` archive export, the verified `T01`, `T03`, and `T06` modules elaborate cleanly (`exit 0`) with zero `sorry`, `admit`, `sorryAx`, or `Classical.choice`.
4. **The next test needed:** Run the same isolated Lean `4.33.0` gate on remaining candidate Lean blocks (`T02`, `T04`, `T05`, `T07`, `T08`, `T09`) if selected for promotion, alongside Jeremy's responses to [JEREMY_CLARIFICATION_QUESTIONS.md](../JEREMY_CLARIFICATION_QUESTIONS.md).
