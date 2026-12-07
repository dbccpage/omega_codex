# Solution B: Integer Structure through S(n)

`AuthorityEffect: None`. Experimental formalization under `experiments/myasi/reports/sn_arithmetic/`. Nothing here has landed in `dag/`, root `lean4/`, or `code/rust/`.

- **Lean 4.33.0 formalization (Init-only, zero `sorry`, zero `admit`):** [`SnInt.lean`](SnInt.lean)
- **Lean compile & `#print axioms` receipt:** [`sn_int_lean_compile.txt`](sn_int_lean_compile.txt)
- **Independent finite cross-checks:** [`verify_sn_arithmetic.py`](verify_sn_arithmetic.py) · [`test_sn_arithmetic.py`](test_sn_arithmetic.py) · [`sn_arithmetic_checks.json`](sn_arithmetic_checks.json)

---

## 1. Three separate ledgers

1. **Ledger 1 — Host metatheory (`S0_lean_core_host`):** Lean 4.33.0 dependent type theory supplying `Type`, `Prop`, inductive types, `Setoid`, `Quotient`, `Quot.sound` (and `propext` where noted in `#print axioms`). Zero `Classical.choice` is used anywhere in [`SnInt.lean`](SnInt.lean).
2. **Ledger 2 — Presentation grammar and allowed operations:**
   - The positive counting carrier `(Tally, empty, tAdd)` from Solution A.
   - Raw opposing-contribution records `BalPair := Tally × Tally` and the balance quotient `BalInt := Quotient balSetoid` (together with the equivalent normalized signed records `SignedInt`).
   - Declared integer report grammars for Lift Policies **L1**, **L2**, and **L3** in Section 4.
3. **Ledger 3 — Problem-specific demands:**
   - Solve additive balance obligations (`a + x = b`, and specifically `1 + x = 0`) while faithfully retaining `(Tally, empty, tAdd)`.
   - Analyzed in the 5-demand atomic basis `B_Int = {I_assoc, I_inv, I_hom, I_inj, I_gen}` over pointed unital magmas `TallyExtension = (G, 0, +, ι)`.

## 2. The concrete obstruction that positive counting cannot satisfy

Inside `(Tally, tZero, tAdd)`, the balance demand *"what added to `1` yields `0`?"* has no solution:

- `tally_no_neg_one` (0 axioms): `¬ ∃ x : Tally, tAdd tOne x = tZero`.
- `tally_balance_obstructed` (0 axioms): whenever `TallyLt b a`, `¬ ∃ x : Tally, tAdd a x = b`.

Adding a two-state sign toggle does **not** solve this faithfully: finite cyclic systems (`ℤ/2ℤ`, `ℤ/3ℤ`) solve all balance equations while collapsing distinct positive counts (`cm_int_drop_inj_z2`, `cm_int_drop_inj_z3`). Faithful retention (`I_inj`) is indispensable.

## 3. Balance completion (`BalInt`) and where natural cancellation is spent

Represent opposing contributions by raw pairs `(a, b) : Tally × Tally` with balance equivalence:

`balEquiv (a, b) (c, d) :↔ tAdd a d = tAdd c b`.

- `balEquiv_refl` (0 axioms) and `balEquiv_symm` (0 axioms) do **not** use cancellation.
- **`balEquiv_trans` (0 axioms):** natural cancellation (`tAdd_cancel_right`) is used **exact here** to cancel `q.1 + q.2` from both sides of `(p.1 + r.2) + (q.1 + q.2) = (r.1 + p.2) + (q.1 + q.2)`.
- **Necessity of cancellation (`cm_noncancellative_trans_fails`, 0 axioms):** on the non-cancellative commutative monoid `(Bool, false, or)`, `(false, false) ~ (true, true)` and `(true, true) ~ (true, false)` both hold, yet `(false, false) ≁ (true, false)`.
- **Shift invariance (`balEquiv_shift`, 0 axioms):** `(a + k, b + k) ~ (a, b)`.
- **Algebraic cancellation ≠ annihilation of records (`balRecord_distinct_same_balance`, `[Quot.sound]`):** `(tOne, tOne) ≠ (tZero, tZero)` as raw opposing-contribution records, while their quotient balance classes agree (`bMk tOne tOne = bMk tZero tZero`).

On `BalInt := Quotient balSetoid`, [`SnInt.lean`](SnInt.lean) proves (zero `Classical.choice`):

- Well-defined addition `bAdd` and opposition `bNeg` by swapping components `(a, b) ↦ (b, a)`.
- Identity (`bAdd_zero_left`, `bAdd_zero_right`), associativity (`bAdd_assoc`), commutativity (`bAdd_comm`), additive inverses (`bAdd_neg_right`, `bAdd_neg_left`), involution (`bNeg_bNeg`), anti-homomorphism (`bNeg_bAdd`), and cancellation (`bAdd_cancel_left`, `bAdd_cancel_right`).
- Additive injective embedding `embedTally : Tally → BalInt` (`embedTally_zero`, `embedTally_add`, `embedTally_inj`).
- Difference generation (`balInt_is_difference`): every `z : BalInt` equals `embedTally a + (- embedTally b)` for some `a, b : Tally`.
- Unique balance solvability (`balInt_solves_all_balances`): every `embedTally a + x = embedTally b` has a unique solution `x : BalInt`.
- **Universal property (`balInt_universal_property`, `[Quot.sound]`):** for **any** group `G` (commutativity of `G` is not even required in the hypothesis!) and any monoid hom `φ : Tally → G`, there exists a **unique** group hom `Φ : BalInt → G` with `Φ (embedTally n) = φ n`.

### Relationship to normalized signed records (`SignedInt`)

`SignedInt` (`zero | pos Tally | neg Tally`, where `pos n` denotes `+(n+1)` and `neg n` denotes `-(n+1)`) is proved isomorphic to `BalInt` via `balIntToSigned` and `signedToBalInt` (`balIntToSigned_signedToBalInt`, `signedToBalInt_balIntToSigned`). This gives a canonical normal form and **derives** `DecidableEq BalInt` and positive apartness `balInt_ne_isApart` (`[Quot.sound]`) without assuming them as extra axioms.

## 4. Deriving commutativity & minimum-demand analysis

### Commutativity is derived, not an independent demand

Over the comparison class `TallyExtension = (G, zero, add, zero_add, add_zero, ι)`, **`group_generated_by_tally_is_comm` (0 axioms)** proves that `I_assoc`, `I_hom`, and `I_gen` already entail `∀ x y : G, x + y = y + x`! Because `Tally` is generated by `tOne` and `ι` preserves addition, all embedded counts and their opposites commute automatically. Counting commutativity as an extra demand in `B_Int` would therefore overcount foundational cost.

### Atomic basis `B_Int = {I_assoc, I_inv, I_hom, I_inj, I_gen}`

- **Sufficiency (`bInt_sufficient`, `[Quot.sound]`):** Any `TallyExtension` with explicit inverse map satisfying `I_assoc ∧ I_inv ∧ I_hom ∧ I_inj ∧ I_gen` is uniquely isomorphic to `BalInt` via a homomorphism extending `ι`.
- **Inclusion-minimality AND minimum cardinality (5) within `B_Int`:** Every single dropped demand admits an explicit Lean countermodel:
  1. Drop `I_inj` → **`cmIntZ2` (`ℤ/2ℤ`, two-state toggle `Bool` with `xor`)** (`cm_int_drop_inj_z2`, 0 axioms) and **`cmIntZ3` (`ℤ/3ℤ` on `Fin 3`)** (`cm_int_drop_inj_z3`, `[propext, Quot.sound]`).
  2. Drop `I_inv` → **`cmIntTally` (`Tally` itself)** (`cm_int_drop_inv_tally`, 0 axioms).
  3. Drop `I_gen` → **`cmIntExtraGen` (`BalInt × Bool` with extra generator `(bZero, true)`)** (`cm_int_drop_gen_extra`, `[propext, Quot.sound]`).
  4. Drop `I_hom` → **`cmIntShifted` (`BalInt` with shifted map `ι n = embedTally (extend n)`)** (`cm_int_drop_hom_shifted`, `[propext, Quot.sound]`).
  5. Drop `I_assoc` → **`cmIntNonAssoc` (`BalInt` with tweaked operation `(-1) ⊕ (-1) := -3`, else `bAdd`)** (`cm_int_drop_assoc_loop`, `[propext, Quot.sound]`): preserves identity, inverses, injective additive retention of `Tally`, and difference generation, while breaking associativity at `((-1) ⊕ (-1)) ⊕ 1 = -2 ≠ -1 = (-1) ⊕ ((-1) ⊕ 1)`.

### Exact apartness fragment required

Only irreflexive inequality (`≠`) is needed to witness the obstruction `1 + x ≠ 0` and injectivity `ι a ≠ ι b` for `a ≠ b`. Full `IsApart (· ≠ ·)` on `BalInt` is derived (`balInt_ne_isApart`) from `SignedInt` decidability rather than assumed.

## 5. Integer S(n) solutions across three lift policies

The tower stage index and glyph budget depend explicitly on **what one lift admits** and **which composition rules are permitted** (never equating the closure-round index with an integer's magnitude `|z|`):

| Lift Policy | Declared Grammar | Fresh Glyph Cost (`k`) & Total (`g`) | Proved Theorem & Scope |
| --- | --- | --- | --- |
| **L1 (One missing balance report per lift)** | G1 (single-glyph-per-value) | `k = 1` per lift; `g = 2M + 1` to cover `[-M, +M]` | `symmetricRange_inj` (`[propext, Quot.sound]`) + Pigeonhole (`SnNat.g1_exact_threshold`): exact threshold `2M + 1`. Round index depends on admission order, not magnitude `|z|`. |
| **L2 (Single polarity rule generating all negative reports)** | G2 delimited unary `{|, #}` extended with `-` (retaining single-word positive readings `|^n # ↦ +n`) | **Exact minimum `k = 1`** (`g = 3`: `{|, #, -}`) | Upper bound: `encodeSignedUnary_inj` (`[Quot.sound]`). Lower bound: `int_g2_zero_fresh_glyph_fails` (0 axioms) shows `k = 0` cannot represent `-1` as a single `|^n #` word while preserving positive readings. |
| **L2' (Pair-composition variant)** | Ordered pairs of delimited unary words `|^a # |^b #` over `{|, #}` | **`k = 0` fresh glyphs** (`g = 2`), occurrence length `|z| + 2` | `encodePairUnary_inj` (`[propext, Quot.sound]`): when ordered pairs of framed words are already permitted, no new primitive glyph is needed — showing explicitly how composition rules govern `k`. |
| **L3 (Batch closure of all differences of `R_N = {0, ..., N-1}`)** | G1 (single-glyph-per-value) | `k = N - 1` fresh glyphs in one batch (`g = 2N - 1`) | `symmetricRange_inj (N - 1)` + Pigeonhole: exact count of distinct differences `a - b` is `2N - 1` (`N - 1` new negative values). |

## 6. Post-construction comparison with conventional `Int`

Only in Section 5, after constructing `BalInt` and proving its intrinsic group laws and universal property, `SnInt.lean` defines `balIntToInt : BalInt → Int` and `intToBalInt : Int → BalInt` and proves `balInt_iso_int` (`[propext, Quot.sound]`): mutual inverses preserving `0`, `+`, `-`, and compatibility with `tallyToNat`.

## 7. Claim-hygiene summary

- **Supports:** Conditional characterization of integer structure up to unique group isomorphism from the 5-demand atomic basis `B_Int = {I_assoc, I_inv, I_hom, I_inj, I_gen}` (with commutativity derived), explicit Grothendieck completion and normalized signed equivalence, and grammar-explicit S(n) lift budgets for policies L1, L2, L2', and L3.
- **Does not support:** Deriving integers from a two-state sign toggle without faithful retention (`I_inj`), or claiming a grammar-independent glyph cost `k` without declaring whether pair composition is already permitted.
- **Narrowest defensible claim:** Relative to Lean's quotient/inductive host and `(Tally, 0, +)`, `{I_assoc, I_inv, I_hom, I_inj, I_gen}` is inclusion- and cardinality-minimal (size 5) in `B_Int`, commutativity follows from `{I_assoc, I_hom, I_gen}`, and under single-word positive meaning retention over `{|, #}` a polarity lift has exact minimum cost `k = 1` fresh glyph (`g = 3`).
- **Next test needed:** Extending the ring structure (multiplication and distributivity) as a separate S(n) slice, testing whether multiplication requires any new primitive glyph or derives from iterated additive composition.
