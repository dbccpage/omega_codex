# Solution A: Natural-Number Structure through S(n)

`AuthorityEffect: None`. Experimental formalization under `experiments/myasi/reports/sn_arithmetic/`. Nothing here has landed in `dag/`, root `lean4/`, or `code/rust/`.

- **Lean 4.33.0 formalization (Init-only, zero `sorry`, zero `admit`):** [`SnNat.lean`](SnNat.lean)
- **Lean compile & `#print axioms` receipt:** [`sn_nat_lean_compile.txt`](sn_nat_lean_compile.txt)
- **Independent finite cross-checks:** [`verify_sn_arithmetic.py`](verify_sn_arithmetic.py) · [`test_sn_arithmetic.py`](test_sn_arithmetic.py) · [`sn_arithmetic_checks.json`](sn_arithmetic_checks.json)

---

## 1. Three separate ledgers (keeping background commitments explicit)

To avoid hiding arithmetic in the background grammar and advertising a one-demand derivation, three ledgers stay separate throughout:

1. **Ledger 1 — Host metatheory (`S0_lean_core_host`):** Lean 4.33.0 dependent type theory supplying `Type`, `Prop`, inductive types, structural recursion/induction, propositional equality `Eq`, and (only in Section 5's external metatheoretic accounting) `propext` and `Quot.sound`. Lean's host metatheory supplies the completed inductive carrier; the self-counting process alone generates an indefinitely extensible sequence of finite repertoires.
2. **Ledger 2 — Presentation grammar and allowed operations:**
   - The base-and-extension counting carrier `Tally` (`empty`, `extend`), explicitly acknowledged as an admitted inductive grammar rather than a zero-cost consequence of bare marks.
   - Finite repertoires `Repertoire R` carrying explicit witnessed pairwise distinctness (`Distinct : RepList R → Prop`) without using `Nat` or `List.length`.
   - Three declared report grammars for S(n) budget analysis: **G1** (single-glyph reports of fixed length 1), **G2** (delimited unary stroke words over `{|, #}` with explicit boundary delimiter `#`), and **G3** (fixed-width `L` binary words over `{0, 1}` plus delimiter `#`).
3. **Ledger 3 — Problem-specific demands:**
   - Process demands on self-counting repertoires: empty base count, retention of prior reports, fixed meaning of retained reports, pairwise distinctness of counted reports, and renewal of the counting demand on the newly enlarged repertoire.
   - Structural atomic basis `B_Nat = {D_sep, D_inj, D_gen}` over the comparison class of pointed endomorphisms `PointedEndo = (C, z, s)`.

## 2. Preserving the meaning of S(n) and separating the counts

In MSS-N / S(n), the three process rules are:
- **Rule 0:** encounter/admit a witnessed obstruction.
- **Rule 1:** resolve the obstruction within the current terms when possible.
- **Rule 2:** otherwise admit further structure that addresses it.

Process rules alone do not pick out `Nat`. Nor are the following five quantities identical:
1. **Tower stage index** (how many forced enlargements have occurred).
2. **Number of retained distinct roles/reports** in a repertoire.
3. **Numeral value** denoted by a report.
4. **Primitive glyph-type budget `g`** of a declared grammar.
5. **Occurrence length** of a spelled word in that grammar.

Similarly, the construction keeps five counting distinctions explicit:
- **Glyph types vs. occurrences:** `{|, #}` has 2 glyph types; `|||#` has 4 occurrences.
- **Reports vs. denoted values:** in `cm_rebinding_meaning`, tokens `false, true` are reports whose denoted values can be rebound unless fixed meaning is demanded.
- **Zero vs. an occurrence of a report denoting zero:** `tower tZero = ∅` has count `0`, whereas `tower tOne = {0}` has count `1 ≠ 0` (`zero_distinct_from_occurrence_of_zero`).
- **Current repertoire vs. prior snapshot:** answering a fixed snapshot `tower tOne` stops growth (`cm_frozen_snapshot`); renewal requires counting the newly enlarged repertoire (`renewed_demand`).
- **Counting the whole repertoire vs. an arbitrary subcollection:** the `{0, 1, 3}` counterexample (`cm_repertoire_013_contains_own_count`) shows that "count the repertoire" alone does not force every finite repertoire to grow — `{0, 1, 3}` has count `3`, which is already in `{0, 1, 3}`!

## 3. Constructed counting object (`Tally`) and its intrinsic laws

`Tally` is defined directly with `empty` and `extend` — **zero `Nat` and zero `List.length` appear anywhere in Sections 1–4 of [`SnNat.lean`](SnNat.lean)**:

- `tally_sep` (`D_sep`, 0 axioms): `extend n ≠ empty`.
- `tally_inj` (`D_inj`, 0 axioms): `extend m = extend n → m = n`.
- `tally_ind` (`D_gen`, 0 axioms): induction / generated-only property.
- `tally_initial` (0 axioms): **universal property (initiality)** in the category of pointed endomorphisms `(X, x0, f)` — existence and uniqueness of `h : Tally → X` with `h empty = x0` and `h (extend n) = f (h n)`.
- `tAdd` defined directly on `Tally`, with `tAdd_assoc`, `tAdd_comm`, `tAdd_cancel_left`, `tAdd_cancel_right`, `tAdd_eq_empty_iff` (all 0 axioms).
- `TallyLt` defined inductively on `Tally` (`tallyLt_irrefl`, `tallyLt_trans`, `tallyLt_extend_iff`).

## 4. The self-counting bridge

`Repertoire R` pairs a raw `RepList R` with a witnessed distinctness proof `Distinct`. The internal count `repCount z s : Repertoire R → C` is defined without `Nat` and proved **order-independent / permutation-invariant**:

- `repCount_swap` (0 axioms): adjacent distinct admissions commute in `repCount`.
- `repCount_ext` (`[propext]`): any two repertoires with identical membership sets have identical `repCount` in any `(C, z, s)`.

For the consecutive tower `tower : Tally → Repertoire Tally` (`tower empty = ∅`, `tower (extend n) = admit n (tower n)`):

1. `tower_mem_iff`: `Mem k (tower n) ↔ TallyLt k n` (exact membership with witnessed distinctness).
2. `repCount_tower`: `repCount empty extend (tower n) = n` (each newly admitted report counts the preceding repertoire).
3. `not_mem_tower`: `¬ Mem n (tower n)` (the current repertoire lacks its own exact count).
4. `admit_answers_preceding`: admitting `n` supplies the answer in `tower (extend n)` while retaining every prior report unchanged.
5. `renewed_demand`: retaining `n` gives the enlarged repertoire count `extend n`, which is again missing (`¬ Mem (extend n) (tower (extend n))`).

**Scope boundary:** This bridge proves indefinite finite extensibility stage by stage. The completed infinite carrier `Tally` is supplied by Lean's host inductive type mechanism (Ledger 1), and this finite argument does not extend automatically to infinite cardinalities.

## 5. Minimum-demand analysis and countermodels

### Comparison class and atomic basis

Over `PointedEndo = (C, z, s)`, declare the 3-element atomic basis:

`B_Nat = {D_sep, D_inj, D_gen}`.

- **Sufficiency (`bNat_sufficient`, 0 axioms):** Any `PointedEndo` satisfying `D_sep ∧ D_inj ∧ D_gen` is uniquely bijective (preserving `z` and `s`) with `Tally`.
- **Inclusion-minimality AND minimum cardinality (3) within `B_Nat`:** Dropping any single demand admits an explicit Lean countermodel:
  1. Drop `D_sep` → **`cmCycle` (`Bool`, `false`, `Bool.not`)**: 2-cycle (`cm_drop_sep_cycle`, 0 axioms).
  2. Drop `D_inj` → **`cmFixedPoint` (`Bool`, `false`, `fun _ => true`)**: absorbing fixed point (`cm_drop_inj_fixedpoint`, 0 axioms).
  3. Drop `D_gen` → **`cmExtraCopy` (`Bool × Tally`, `(false, empty)`, `fun (b, n) => (b, extend n)`)**: extra ungenerated component (`cm_drop_gen_extra_copy`, 0 axioms). Note that `sep_and_inj_force_no_fin` (`[propext, Quot.sound]`) proves no finite `Fin n` satisfies `D_sep ∧ D_inj`, so an infinite countermodel is mathematically forced here!
- **Process-level countermodels also proved in `SnNat.lean`:**
  - `cm_repertoire_013_contains_own_count` (0 axioms): `{0, 1, 3}` already contains its own count.
  - `cm_missing_extension` (`[propext]`): partial step on `Fin 3` halts at `2`.
  - `cm_rebinding_meaning` (0 axioms): rebinding `meaning false := 2` satisfies the count on 2 tokens without admitting a 3rd.
  - `cm_erasing_distinctions` (`[propext]`): collapsing `{0, 1}` to `{0}` drops the count back to `1`.
  - `cm_frozen_snapshot` (`[propext]`): counting snapshot `tower 1` stays satisfied inside `tower 2`.
  - `cm_idempotent_addition` (0 axioms): `(Bool, false, or)` is a commutative monoid failing cancellation.

### Cardinality-minimality vs. inclusion-minimality vs. logical weakness

Within the 3-element basis `B_Nat`, `{D_sep, D_inj, D_gen}` is the unique sufficient subset, so it is both inclusion-minimal and cardinality-minimal (size 3). No incomparable minimal subset exists inside `B_Nat`. Note that bundling initiality (`∃! h, ...`) into one categorical sentence does not reduce foundational cost; it packages the same obligations into a single higher-order axiom.

### Exact apartness fragment required

`B_Nat` does **not** import full `IsApart`, tightness, or global decidable equality. `D_sep` uses only `≠` against `z`, and `D_inj` uses equality on `s`. Full positive apartness `IsApart (· ≠ ·)` on `Tally` is **derived** (`tally_ne_isApart`, 0 axioms), not assumed.

## 6. S(n) presentation budget results

Using Lean's `Nat`/`Fin` strictly as **external metatheoretic audit accounting** (Section 5 of `SnNat.lean`):

| Declared Grammar | Primitive Glyph Types (`g`) | Occurrence Length for `0..n-1` | Proved Bound Type & Theorem |
| --- | --- | --- | --- |
| **G1:** Fixed-length-1 single-glyph reports | `g = n` | `1` | **Exact minimum** (`g1_exact_threshold`, `[propext, Quot.sound]`): `Fin n` suffices; any `m < n` fails by `pigeonhole_fin`. Each new count forces `+1` primitive glyph. |
| **G2:** Delimited unary stroke words `{|, #}` | `g = 2` (constant) | `n + 1` (linear) | **Upper bound `g = 2` for all finite counts** (`encodeUnary_inj`, `encodeUnary_prefix_free`, 0 axioms); **exact minimum** for self-delimiting unary with `≥ 2` values since fixed-length-1 over 1 glyph fails (`g1_exact_threshold 2`). Delimiter `#` is explicitly priced as a glyph! |
| **G3:** Fixed-width `L` binary words `{0, 1}` (+ `#`) | `g = 3` (2 digits + delimiter) | `L + 1` | **Exact capacity lower bound** (`g3_binary_width_lower_bound`, `[propext, Quot.sound]`): width `L` cannot injectively encode `n > 2^L` counts. |

Thus adding a new number-value (`n`) forces a new primitive glyph type under G1, whereas under G2 or G3 it increases occurrence length while holding the primitive glyph inventory constant.

## 7. Post-construction comparison with conventional `Nat`

Only in Section 6, after constructing `Tally` and proving its intrinsic laws, `SnNat.lean` defines `tallyToNat : Tally → Nat` and `natToTally : Nat → Tally` and proves `tally_iso_nat` (0 axioms): mutual inverses preserving base (`empty ↔ 0`), step (`extend ↔ Nat.succ`), and addition (`tAdd ↔ Nat.add`).

## 8. Claim-hygiene summary

- **Supports:** Conditional characterization of natural-number structure up to unique isomorphism from `{D_sep, D_inj, D_gen}` over pointed endomorphisms; verified self-counting finite repertoire tower with order-independent counts; exact grammar-relative S(n) budget thresholds for G1, G2, G3.
- **Does not support:** Generating an infinite completed type without Ledger 1's inductive host, or forcing `g(n) = n` independently of the declared report grammar.
- **Narrowest defensible claim:** Relative to Lean's inductive host and the declared grammar/demand ledgers, `{D_sep, D_inj, D_gen}` is inclusion- and cardinality-minimal (size 3) in `B_Nat`, and the consecutive self-counting tower forces indefinite finite repertoire growth under retention, fixed meaning, distinctness, and demand renewal.
- **Next test needed:** Extending the S(n) grammar ledger to variable-length self-delimiting binary prefix codes (Kraft-inequality accounting) if tighter occurrence-length minimums are sought.
