# Anomalon `sn_arithmetic`: First Admission, `Ch03` Tower Bridge, `S(n)` for `Nat`, `Int`, `Z[i]`, `Q[i]` Localization, and Harvested `0_jeremys_insanity` `S(N)`/`MSS-N` Data

`AuthorityEffect: None`. Experimental formalization relocated from `experiments/myasi/reports/sn_arithmetic/` to `experiments/anomalon_cosmos/sn_arithmetic/`. Nothing here has landed in `dag/`, root `lean4/`, or `code/rust/`.

Working status (**Anomalon**; `ANA-000 = Pre-Genesis`; `S(n)` ANA-level assignment deferred until dependencies settle):

- **Lean 4.33.0 formalization (`Init`-only, zero `sorry`, zero `Classical.choice`, `-DwarningAsError=true`):** [`SnArithmetic.lean`](SnArithmetic.lean)
- **Executable finite cross-checks & Lean `#print axioms` auditor (`unittest` included):** [`verify_sn_arithmetic.py`](verify_sn_arithmetic.py)
- **Unified compile, axiom, and finite check receipt:** [`sn_arithmetic_receipt.json`](sn_arithmetic_receipt.json)

Note: Fugu Max / Fugu Ultra V2 consultation was skipped in this slice by user instruction so API budget stays reserved for harder problems.

---

## 1. Preserved First Fragment

> The chapter file supplies a general framework for admissible extensions. The natural-number file supplies a particular self-counting construction within an explicitly admitted base-and-extension grammar. Combining them requires a bridge showing how the counting demand produces the relevant obstruction and makes an extension necessary under the declared terms.

---

## 2. Three Separate Ledgers

To keep background commitments explicit rather than hidden inside syntax:

1. **Ledger 1 — Host metatheory (`S0_lean_core_host`):** Lean 4.33.0 dependent type theory supplying `Type`, `Prop`, inductive types, structural recursion, propositional equality `Eq`, `Setoid`, `Quotient`, `Quot.sound`, and `propext`. Zero `Classical.choice` and zero `sorryAx` appear anywhere in [`SnArithmetic.lean`](SnArithmetic.lean).
2. **Ledger 2 — Presentation grammar and allowed operations:**
   - Pre-grammar abstract report states `FirstAdmissionSystem` (arbitrary carrier `R` and abstract distinct labels `cZero ≠ cOne`, before `Tally` exists).
   - Inductive base-and-extension counting carrier `Tally` (`empty`, `extend`) with `tAdd`, `tMul`, finite distinct repertoires `Repertoire R`, integer balance quotient `BalInt := Quotient balSetoid`, normalized `SignedInt`, Gaussian integer pairs `SnGauss := BalInt × BalInt`, and Gaussian rational localization `SnGaussRat := Quotient qSetoid` (`Frac(Z[i]) ≅ Q[i]`).
   - Declared glyph grammars **G1**, **G2**, **G3** (`Nat`), **L1/L2/L2'/L3** (`Int`), **C1/C2** (`SnGauss`), and **Q1/Q2** (`SnGaussRat`).
3. **Ledger 3 — Problem-specific demands & terms:**
   - First-admission terms (`T_report`, `T_retain`, `T_distinct`, `T_renew`).
   - Atomic demand bases `B_Nat = {D_sep, D_inj, D_gen}`, `B_Int = {I_assoc, I_inv, I_hom, I_inj, I_gen}`, `B_Gauss = {C_hom, C_inj, C_quad, C_gen}`, and `B_GaussRat = {Q_hom, Q_inj, Q_inv, Q_gen}`.

---

## 3. First Admission (On Terms) and the `Ch03` Tower Bridge

In [`Ch03_SnMssnCapacity.lean`](../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean), a `WitnessTower` connects `Stage`s (`glyphCount`, `Expr`, `rep`) via `LawfulLift`s. That framework alone creates no counting obligation (`ch03_alone_no_demand` constructs a stationary `WitnessTower Unit` with `addedGlyphs = 0` at every stage). Likewise, an `Empty` expression space cannot emit any report at all (`no_report_in_empty_expr`) and cannot lift at zero glyph cost to `Unit` (`ch03_empty_stage_blocks_zero_cost_to_unit`).

Before adopting `Tally := empty | extend`, `SnArithmetic.FirstAdmission` (§1.1, using **zero `Tally` and zero `Nat`**) isolates the four terms under which starting from an empty repertoire forces a first admission (a report `r0` denoting `cZero`) and then forces a second distinct report `r1 ≠ r0` denoting `cOne`:

| Term | Statement in `FirstAdmissionSystem` | What breaks when dropped (halting at ≤ 1 report) |
| --- | --- | --- |
| **`T_report`** | Stage supplies a report `r0` with `val0 r0 = cZero` for the empty repertoire `[]`. | `cm_fa_drop_report_empty` (`R = Empty`): 0 reports emitted; construction never begins. |
| **`T_retain`** | Admitted `r0` is retained inside the next counted repertoire `rep1` (not stored off-sheet). | `cm_fa_drop_retain_external` (`rep1 = []`): repertoire count stays `cZero`, answered by `r0`; halts at 1. |
| **`T_distinct`** | Retaining `r0` preserves its prior meaning (`val1 r0 = val0 r0`) and makes `count rep1 = cOne ≠ cZero`. | `cm_fa_drop_distinct_rebind` (`val1 () := cOne`): rebinding turns `r0` into the answer for `[()]`; halts at 1. |
| **`T_renew`** | Counting demand re-applies on `rep1`: stage requires a report `r1` with `val1 r1 = count rep1`. | `cm_fa_drop_renew_one_shot`: one-shot reporting stops after answering `[]`; halts at 1. |

Under `T_report ∧ T_retain ∧ T_distinct ∧ T_renew`, `first_four_terms_force_second_distinct_report` derives two distinct reports `r1 ≠ r0` with `val1 r0 = cZero` and `val1 r1 = cOne`.

### Bridging `Ch03_SnMssnCapacity` to `SnNat`

In §1.2 and `SnNat.ch03_bridge_tower_exact_obstruction`:

1. `SnNat.tower` builds consecutive repertoires `∅`, `{0}`, `{0, 1}`, ... (`tower_mem_iff`: `Mem k (tower n) ↔ TallyLt k n`) whose self-counts satisfy `repCount_tower` (`repCount empty extend (tower n) = n`) and `not_mem_tower` (`¬ Mem n (tower n)`).
2. By `natToTally_inj` and `repCount_tower`, the first `n + 2` tower repertoires have `n + 2` pairwise distinct self-counts.
3. For any `Ch03` `Stage` over `Fin (n + 2)` with `glyphCount = n + 1` and `HasCapacity id S`, `ch03_counting_obstruction_at_stage` constructs an explicit `Obstruction` via `fin_pigeonhole` (`0 Classical.choice`, `0 propext`), refutes `Eliminable` and `Resolves id S`, and `ch03_counting_forces_minimal_lift` yields an `EvolutionStep.minimalLift` with exact minimal glyph increment `k = 1` (`n + 1 → n + 2`).

Boundary reminder: `cm_repertoire_013_contains_own_count` shows that `{0, 1, 3}` already has count `3 ∈ {0, 1, 3}`, so "count the repertoire" without consecutive construction and preservation terms does not force indefinite expansion.

---

## 4. `S(n)` for Natural Numbers (`SnNat`)

- **Intrinsic core (§§2.1–2.3, zero `Nat`, zero `List.length`):** `Tally` (`empty`, `extend`), `tAdd` (commutative cancellative monoid), **`tMul`** (commutative semiring with zero divisors excluded: `tMul_comm`, `tMul_assoc`, `tMul_distrib_left`, `tMul_eq_empty_iff`), `TallyLt`, permutation-invariant `repCount` (`repCount_swap`, `repCount_ext`), and derived positive apartness `tally_ne_isApart`.
- **Atomic basis `B_Nat = {D_sep, D_inj, D_gen}` on `PointedEndo = (C, z, s)` (§2.4):**
  - `bNat_sufficient` shows these 3 demands characterize `Tally` up to unique bijection preserving `(z, s)`.
  - Independence countermodels: `cm_drop_sep_cycle` (`Bool`, `not`), `cm_drop_inj_fixedpoint` (`Bool`, `const true`), `cm_drop_gen_extra_copy` (`Bool × Tally`; `sep_and_inj_force_no_fin` establishes that no finite carrier models `D_sep ∧ D_inj`), plus process countermodels (`cm_missing_extension`, `cm_rebinding_meaning`, `cm_erasing_distinctions`, `cm_frozen_snapshot`, `cm_idempotent_addition`).
- **Presentation budgets (§2.5, external `Nat`/`Fin` accounting):**
  - **G1** (fixed-length-1 single glyphs): exact minimum threshold `g = n` (`g1_exact_threshold`).
  - **G2** (delimited unary `{|, #}`): constant `g = 2` (prefix-free `encodeUnary_prefix_free`), linear occurrence length `n + 1`.
  - **G3** (fixed-width `L` binary words over `{0, 1}` + `#`): width lower bound `n ≤ 2^L` (`g3_binary_width_lower_bound`).
- **Post-construction isomorphism (§2.6):** `tally_iso_nat` matches `Tally` with Lean `Nat` for `0`, `succ`, `+`, and `*`.

---

## 5. `S(n)` for Integers (`SnInt`)

- **Balance obstruction & quotient (`BalInt := Quotient balSetoid`, §§3.1–3.2):**
  - `tally_no_neg_one` and `tally_balance_obstructed` show `a + x = b` fails in `Tally` whenever `b < a`.
  - On opposing-contribution pairs `(a, b) : Tally × Tally` with `balEquiv (a, b) (c, d) ↔ a + d = c + b`, natural cancellation `tAdd_cancel_right` is spent specifically in `balEquiv_trans`; `cm_noncancellative_trans_fails` witnesses transitivity failure on `(Bool, false, or)`. Raw records stay distinct (`balRecord_distinct_same_balance`: `(1, 1) ≠ (0, 0)` while classes agree).
  - Addition `bAdd`, opposition `bNeg`, difference representation `balInt_is_difference`, unique balance solving `balInt_solves_all_balances`, Grothendieck initial-group property `balInt_universal_property` (valid for non-abelian target groups as well), normalized canonical form `SignedInt`, derived `DecidableEq BalInt`, and `balInt_ne_isApart`.
- **Intrinsic ring multiplication & quadratic obstruction (§3.2):**
  - `bMul` lifted from `(ac + bd, ad + bc)` satisfies commutativity, associativity, distributivity, `0`, `1`, and zero-product absence (`balInt_mul_eq_zero_iff`).
  - `bMul_self_eq_embedTally` shows every square `x * x` lands in `embedTally m`, yielding `balInt_sq_add_sq_eq_zero_iff` (`a^2 + b^2 = 0 ↔ a = 0 ∧ b = 0`) and **`balInt_no_sqrt_neg_one` (`¬ ∃ x : BalInt, x^2 + 1 = 0`)**.
- **Atomic basis `B_Int = {I_assoc, I_inv, I_hom, I_inj, I_gen}` (§3.3):**
  - `group_generated_by_tally_is_comm` **derives commutativity** from `{I_assoc, I_hom, I_gen}`.
  - `bInt_sufficient` gives unique group isomorphism to `BalInt`, with 6 independence countermodels (`ℤ/2ℤ`, `ℤ/3ℤ`, `Tally`, `BalInt × Bool`, shifted embedding, non-associative loop `(-1) ⊕ (-1) = -3`).
- **Lift-policy S(n) budgets (§3.4) & isomorphism (§3.5):**
  - **L1** (one missing report per lift, G1): `g = 2M + 1` on `[-M, +M]` (`symmetricRange_inj`).
  - **L2** (single polarity rule extending `{|, #}` with `-` under single-word positive retention): exact minimum `k = 1`, `g = 3` (`encodeSignedUnary_inj` & `int_g2_zero_fresh_glyph_fails`).
  - **L2'** (ordered pairs of delimited unary words over `{|, #}`): `k = 0`, `g = 2` (`encodePairUnary_inj`).
  - **L3** (batch differences of `{0..N-1}`, G1): `k = N - 1` new negatives (`2N - 1` classes total).
  - `balInt_iso_int` matches `(BalInt, 0, 1, +, -, *)` with Lean `Int`.

---

## 6. `S(n)` for Complex / Gaussian Integers (`SnComplex`: `SnGauss := Z[i]`)

Driven directly by `balInt_no_sqrt_neg_one`, Section 4 constructs Gaussian integers `SnGauss := { re : BalInt, im : BalInt }` while keeping **analytic continuum completion (`ℤ[i] → ℚ[i] → ℝ → ℂ`) strictly separate**.

- **Ring & norm properties (§§4.1–4.2):**
  - Commutative ring laws (`gAdd_*`, `gMul_*`), faithful ring embedding `embedInt`, quadratic resolution **`gI_sq_add_one` (`gI^2 + 1 = 0`)**, conjugation `gConj` (`gMul_conj_eq_norm`), multiplicative norm `gNorm (z * w) = gNorm z * gNorm w` (`gNorm_mul`), integral domain `snGauss_no_zero_divisors`, and derived `snGauss_ne_isApart`.
  - **Explicit boundary to `Q[i]` and `C`:** `snGauss_no_half` verifies `¬ ∃ z : SnGauss, 2 * z = 1`, keeping multiplicative division and Cauchy/Dedekind continuum limits outside `SnGauss`.
- **Polynomial quotient & atomic basis `B_Gauss = {C_hom, C_inj, C_quad, C_gen}` (§4.3):**
  - `snGauss_universal_property` factors every `BalInt`-ring hom `φ : BalInt → R` paired with a root `j^2 + 1 = 0` uniquely through `SnGauss`.
  - `bGauss_sufficient` establishes unique ring isomorphism with `SnGauss` from `B_Gauss`, with 4 independence countermodels:
    1. Drop `C_inj`: **`cmGaussZ5`** (`Fin 5`, `j = 2` where `2^2 + 1 ≡ 0 mod 5`).
    2. Drop `C_quad`: **`cmGaussDual`** (dual numbers `BalInt × BalInt` with `ε^2 = 0 ≠ -1`).
    3. Drop `C_gen`: **`cmGaussProd`** (`SnGauss × SnGauss` containing `(1, 0)` outside span).
    4. Drop `C_hom`: **`cmGaussSwappedHom`** (`SnGauss` with `ι` swapping `bZero` and `bOne`).
- **Complex S(n) glyph budgets (§4.4):**
  - **Policy C1** (`{mark, delim, minus}` plus `imagSep`, retaining single-word `BalInt` forms): `gauss_g3_zero_fresh_glyph_fails` (`k = 0` fails) and `encodeSignedGauss_inj` (`k = 1`, `g = 4`).
  - **Policy C2** (ordered 4-tuples of delimited unary words over `{mark, delim}`): `encodePairGauss_inj` (`k = 0`, `g = 2`).

---

## 7. `S(n)` for Gaussian Rationals (`SnGaussRat := Q[i]`, Localization `Z[i] → Q[i]`)

Driven directly by `snGauss_no_half` (`¬ ∃ z : SnGauss, 2 * z = 1`), Section 5 of [`SnArithmetic.lean`](SnArithmetic.lean) constructs the algebraic localization **`SnGaussRat := Quotient qSetoid`** (`Frac(Z[i]) ≅ Q[i]`) while keeping algebraic closure and Archimedean/Cauchy completion (`Q[i] → C`) explicitly separated.

- **Localization quotient & zero-divisor obstruction (§5.1):**
  - Raw records `GaussFracRaw := { num : SnGauss, den : SnGauss, den_ne : den ≠ gZero }` satisfy cross-product equivalence `qEquiv p q ↔ gMul p.num q.den = gMul q.num p.den`.
  - Transitivity `qEquiv_trans` explicitly spends integral-domain cancellation (`gMul_cancel_right` derived from `snGauss_no_zero_divisors`); `cm_zero_divisor_localization_trans_fails` witnesses transitivity failure over `Fin 6` via `(0, 1) ~ (0, 2) ~ (3, 2)` while `(0, 1) ≁ (3, 2)`.
  - Raw pairs stay distinct (`qRecord_distinct_same_ratio`), `DecidableEq SnGaussRat` is constructed from `qEqBool` (`0 Classical.choice`), and `snGaussRat_ne_isApart` yields positive apartness.
- **Field structure, division, and denominator rationalization (§5.2):**
  - Ring/field laws (`qAdd_*`, `qMul_*`, `qOne_ne_qZero`, `qMul_inv_right`, `snGaussRat_no_zero_divisors`), faithful ring embedding `embedGauss` preserving `qI_sq_add_one`, conjugation `qConj` (`qMul_conj_eq_norm`), and multiplicative norm `qNorm`.
  - **`snGaussRat_resolves_half`** resolves `2 * (1/2) = 1` via `qHalf`, and **`snGaussRat_solves_all_nonzero_div`** yields a unique solution `z = b / a` to `a * z = b` for all `a ≠ qZero`.
  - **`qRat_real_den_rep`** rationalizes denominators (`z / w = (z * conj(w)) / norm(w)`) so `Frac(Z[i])` coincides with `{ (r + j i) / d : d ∈ Z \ {0} }`.
- **Initial localization property & atomic basis `B_GaussRat = {Q_hom, Q_inj, Q_inv, Q_gen}` (§5.3):**
  - **`snGaussRat_universal_property`** factors every ring hom pair `(φ : SnGauss → T, inv : ∀ d ≠ 0, φ d · inv d = 1)` constructively (`0 Classical.choice`) through a unique ring hom `Φ : SnGaussRat → T`.
  - **`bGaussRat_sufficient`** shows `Q_hom ∧ Q_inj ∧ Q_inv ∧ Q_gen` yields a bijective ring isomorphism with `SnGaussRat`, with 4 independence countermodels:
    1. Drop `Q_inv`: **`cmQRatGauss`** (`SnGauss`, where `2` lacks an inverse by `snGauss_no_half`).
    2. Drop `Q_inj`: **`cmQRatUnit`** (zero ring `Unit`, forced under `Q_hom ∧ Q_inv` whenever any nonzero Gaussian integer is collapsed).
    3. Drop `Q_gen`: **`cmQRatProd`** (`SnGaussRat × SnGaussRat` missing `(qOne, qZero)`).
    4. Drop `Q_hom`: **`cmQRatSwappedHom`** (`SnGaussRat` with `ι` swapping `gOne` and `gNeg gOne` while fixing `gZero` so `Q_inv` still holds).
- **Canonical reduced normal form & `Q1`/`Q2` glyph budgets (§5.4):**
  - `gaussRatToCanon` reduces each rationalized `(r, j, d)` (`d > 0`) by `g = gcd(gcd(|r|, |j|), d)` (`gaussRatCanonTuple_respects`, `canonToGaussRat_gaussRatToCanon`).
  - **Policy Q1** (5 glyphs `{mark, delim, minus, imagSep, fracSep}`, `k = 1` over `C1`): `gaussRat_g4_zero_fresh_glyph_fails` shows `1/2` is absent from `SnGauss`, and `encodeSignedGaussRat_inj` gives injectivity.
  - **Policy Q2** (2 glyphs `{mark, delim}`, `k = 0`): `encodePairGaussRat_inj` encodes canonical `(re, im, d - 1)` triples without new glyphs.
- **Explicit pre-continuum boundary (`Q[i]` vs. algebraic closure & Cauchy `C`, §5.5):**
  - Constructive strong induction `nat_no_sqrt_two` (`m^2 ≠ 2 n^2` for `n > 0`) lifts via `qRat_real_den_rep` to **`snGaussRat_no_sqrt_two` (`¬ ∃ z : SnGaussRat, qMul z z = qTwo`)**.
  - **`heron_step_residual`** characterizes `heronStep x := (1/2)(x + 2/x)` (`(heronStep x)^2 - 2 = (x^2 - 2)^2 / (4 x^2)`): finite rational iterates drive residual error toward `0` while `√2` remains outside `Q[i]`, separating algebraic localization cleanly from Cauchy/Archimedean completion.

---

## 8. Harvested `S(N)` / `MSS-N` Data from `0_jeremys_insanity/` (`SnTowerData`)

Section 6 of [`SnArithmetic.lean`](SnArithmetic.lean) (`SnArithmetic.SnTowerData`) consolidates all `S(N)` / `MSS-N` structures, theorems, countermodels, and scope fences harvested from [`experiments/0_u0_u1_genesis_results/0_jeremys_insanity/`](../../0_u0_u1_genesis_results/0_jeremys_insanity/README.md) while keeping the historical files in `0_jeremys_insanity/` intact for SHA-256 and receipt custody:

| Source Folder / File | Harvested `S(N)` / `MSS-N` Data | Representation in `SnTowerData` / Status |
| --- | --- | --- |
| `gemini/jeremys_insanity.lean` (§§3, 15, 16) | Hardened `LawfulLift` (`retract_off_image_none`, `preservesPrior`), `capacity_lower_bound_of_resolves`, `EvolutionStep` uniqueness, `CertifiedStage` (`O023`), `ForgetEmbedCompat` (`O055`), decoding boundary (`O030`), `glyphTally` (`O025`), `lookahead_beats_greedy_tie` (Prompt 6), stabilization vs. `cantor_demand_driver_step` (`O029` / Prompt 7) | Formalized in `SnTowerData` §§5.1, 5.3 (reusing `FirstAdmission.Stage` / `LawfulLift` / `WitnessTower`). |
| `genesis_original/03_review_glyph_growth.md` & `04_review_read_and_update.md` | Item count vs. fresh glyph separation (`a, aa, aaa` with length readout adds `0` fresh glyphs; `cap(g) = g` is load-bearing); off-image withdrawal underdetermination at `z` | `zero_fresh_glyph_unary_word_control`, `off_image_withdrawal_underdetermined` (§5.1). |
| `glm/jeremys_insanity.lean` & `combined/Combined.lean` | `pow2`, `UofS`, `Move`/`cost`, `eliminate_floor`, `SubsetSchedule` (scoped `GLM.Universe`), `S_one_forced`/`S_two_forced`/`S_three_range`, `U_min_frugal` (`D16`), `U_grows`, `frugal_delta`, `greedy_delta`, `glm_diagonal` (`D14`), `{a}` 3-way counterexample (`D13`), `List (Fin 1)` capacity leak, off-image `retract` contrast | Formalized and explicitly scoped to `SubsetSchedule` in §5.2 (`unbounded_list_violates_hasCapacity_id`). |
| `combined/BALLOT_RESOLUTION.md` | `D1–D16` (`GLM`) and `§6` (`#1–#6`) reconciliation: `S(n)` = naming pressure (`D1`), `g(0) = 0` (`D2`), `MSS-N` = Minimum Symbol System (`D6`), finite rungs + filtered ind-object (`D9`), selection-policy relativity (`D11`), `D13`/`D14`/`D15`/`D16`, multi-axis cost vector (`§6 #2`) | Preserved as explicit scope fences on `SnTowerData` (see `README` summary below). |
| `cosmos/cosmos.md` (`G39`) & `gemini/mssn_reading.md` | `G39` tuple mismatch `(2, 4, 6, 1, 0) ≠ (2, 3, 4, 5, 6)` (`KEEP_AS_KILL`); Layer-3 Riemann quarantine (`F(s) = (4s-1)(4s-3)` off-line symmetry control & non-unique `2ℕ + 3ℕ` splits of `6`) | `cosmos_g39_tuples_disagree`, `mssn_reading_symmetry_off_line_zeros`, `mssn_reading_nonunique_factorization_2_3` (§5.3). |

### Consolidated Ballot & Scope Fences (`D1–D16`, `§6`)

- **`D1` / `D6` / `D13`:** Codex `S(n)` is naming pressure and `MSS-N` expands to **Minimum Symbol System**; `SubsetSchedule` (`S(n + 1) ≤ 2^{S(n)}`) is a modeling postulate of the subset-naming family (`{a}` facing 3-way separation exits via `pow2 1 < 3`), not a global genesis law.
- **`D14` & Review 03:** Diagonalization (`glm_diagonal`) exhibits an unnamed saying over existing glyphs and does not force a `+1` glyph increment; fresh-glyph lower bounds hold relative to declared capacity laws such as `cap(g) = g` (`capacity_lower_bound_of_resolves` vs. `zero_fresh_glyph_unary_word_control`).
- **`D11` & `D16`:** Within `SubsetSchedule`, `frugal` (`S(n) = n`) pointwise minimizes backlog (`U_min_frugal`: `[1, 1, 2, 5, 12, 27, 58]` vs. greedy `[1, 1, 2, 12, ...]`), yet minimal steps remain tie-dependent (`lookahead_beats_greedy_tie`).
- **`D12` & `G39`:** `Cosmos.G39` tuples are kept killed, and Layer-3 zeta/RH extensions remain quarantined from the finite `S(n)`/`MSS-N` core (`mssn_reading_symmetry_off_line_zeros`, `mssn_reading_nonunique_factorization_2_3`).

---

## 9. Claim-Hygiene Summary

1. **What it supports:**
   - Pre-grammar 4-term necessity and independence countermodels for admitting `0` from an empty repertoire and forcing a distinct `1` before accepting `Tally`.
   - Concrete bridge linking `Ch03_SnMssnCapacity`'s `Stage`/`LawfulLift`/`EvolutionStep.minimalLift` to `SnNat.tower`.
   - Standalone `Init`-only Lean 4.33.0 (`0 sorry`, `0 Classical.choice`) characterizations of `Tally` (`+`, `*`), `BalInt` (`+`, `-`, `*`), `SnGauss := Z[i]` (`+`, `-`, `*`, norm, integral domain), `SnGaussRat := Q[i]` (`Frac(Z[i])` field localization resolving `2z = 1` and nonzero division, canonical reduced normal form, `Q1`/`Q2` budgets, `√2` absence, and exact Heron residual identity), and the consolidated `0_jeremys_insanity` `S(N)`/`MSS-N` controls (`SnTowerData`).
2. **What it does not support:**
   - Generating an infinite completed type without Ledger 1's inductive/quotient host.
   - Reaching algebraic closure (`√2`) or analytic continuum `C` (`Q[i] → C`) without a separate Archimedean/Cauchy completion or algebraic closure layer.
   - Treating `SubsetSchedule` (`GLM.Universe`), `Cosmos.G39` tuples, or Layer-3 zeta analogies as global `S(n)` theorems, or assigning an Anomalon `ANA-n` level or grammar-independent glyph cost `k`.
3. **Narrowest defensible claim:**
   - Under the declared pre-grammar terms (`T_report`, `T_retain`, `T_distinct`, `T_renew`), an empty repertoire forces admission of `0` and a distinct second report; relative to Lean's constructive inductive/quotient host and declared grammars, `{D_sep, D_inj, D_gen}` (`Tally`), `{I_assoc, I_inv, I_hom, I_inj, I_gen}` (`BalInt`), `{C_hom, C_inj, C_quad, C_gen}` (`Z[i]`), and `{Q_hom, Q_inj, Q_inv, Q_gen}` (`Q[i]`) are inclusion-minimal within their stated comparison classes, `S(n)` glyph increments depend explicitly on permitted composition and capacity rules, and `z^2 = 2` remains obstructed in `Q[i]` (`snGaussRat_no_sqrt_two`).
4. **Next test needed:**
   - Formalize the separated completion boundary **`Q[i] → R_Cauchy → C`** (Archimedean Cauchy sequences / moduli vs non-Archimedean or finite-resolution quotient alternatives) using the Heron residual sequence `heronStep` as an explicit rational witness without collapsing the finite algebraic core into continuum assumptions.
