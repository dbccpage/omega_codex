---
id: "DER-209"
code: "SIDE-RECORD-MINIMUM-AND-CODE-COUNT-MINIMUM"
title: "Side-Record Minimum: b Side Bits Recover the Profile iff Every Fibre Holds at Most 2^b Profiles; Task-Sufficient Code-Count Minimum (Codebook Cost Excluded)"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "SideRecordMinimum"
lean_file: "fm/lean/Math/InformationTheory/SideRecordMinimum.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/side_record_minimum_verification.json"
parents:
  - "OWE-01"
  - "DER-26"
  - "DER-184"
  - "DER-11"
  - "TFQ-0626"
  - "DER-24"
children:
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_side_record_minimum_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-209: Side-Record Minimum: b Side Bits Recover the Profile iff Every Fibre Holds at Most 2^b Profiles; Task-Sufficient Code-Count Minimum (Codebook Cost Excluded)

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: structural obstruction (the two floors) and operational specification (the attaining encoder and decoding table). No performed witnessing, no physical reading.

**The model.** The source domain is a finite list `X : List α` (it may be empty; duplicates do not change any count). A summary is `C : α → β` and a profile is `s : α → γ`, both supplied, with decidable equality on `β` and `γ`. The fibre over a summary value `y` is the set of listed `x` with `C x = y`.

    mult X C s y  = number of distinct profiles s x in the fibre over y
    maxMult X C s = the largest mult over the summaries attained on X.

**Side-record minimum.**

- Task: exact recovery of the profile `s x`, for every `x` in `X`, from the summary `C x` together with a side record of `x`.
- Comparison class: every deterministic side encoder `side : α → Nat` with values below `2^b` (equivalently, `Bool` strings of length exactly `b`), together with any decoding table `d : β → Nat → Option γ` shared by encoder and decoder.
- Cost measure: the fixed side length `b` in bits. Excluded from the cost: the shared decoding table, the encoder's specification, the summary `C` and any verification machinery.
- Value: a `b`-bit side record recovers the profile iff `maxMult X C s ≤ 2^b`. The least such `b` is `clog2 (maxMult X C s)`, the ceiling of the base-2 logarithm, and one bit fewer fails when that number is positive.

**Code-count minimum.**

- Task: decode the query `Q : α → γ` on `X` from an encoding.
- Comparison class: every encoding `e : α → ζ` (any type `ζ` with decidable equality) that admits a total decoder `dec : ζ → γ` with `dec (e x) = Q x` on `X`.
- Cost measure: the number of distinct codes attained on `X` (`codeCount X e`). It is not bit length and not runtime.
- Value: `codeCount X Q`, attained by `e := Q`.

**Decided fixtures.** The three-bit record under the sum needs exactly 2 side bits; for all 216 pairs of a two-valued summary and a three-valued question on a three-point domain the minimum equals an independent brute-force search; a small witness is decoded with two codes while the identity and an added query are not decodable.

## §2. Derivation

Step 1 (counting floor). `length_le_of_cover`: a duplicate-free list `L` (`ND L`) each of whose entries is `f c` for some `c < N` has `L.length ≤ N`. The count is `pigeonhole_inj_le` of DER-26. `cover_needs_ND`: for the list `[0, 0]` the cover exists with `N = 1` and the length bound fails, so duplicate-freeness is used.

Step 2 (side-record floor). `SideRecovers X C s b side` says: `side x < 2 ^ b` on `X`, and some table `d` has `d (C x) (side x) = some (s x)` on `X`. `side_record_lower_bound`: `SideRecovers X C s b side → mult X C s y ≤ 2 ^ b` for every `y`. Within one fibre, distinct profiles need distinct side values.

Step 3 (attainment). `side_record_attained`: `maxMult X C s ≤ 2 ^ b → SideRecovers X C s b (sideIndex X C s)`. The encoder `sideIndex` is the index of the profile within its fibre; the table is `tableDecoder`, built from the whole carrier.

Step 4 (the exact condition). `side_record_iff`: `(∃ side, SideRecovers X C s b side) ↔ maxMult X C s ≤ 2 ^ b`. `side_bits_iff`: the same with `SideBitsRecover` (side records as `List Bool` of length exactly `b`), transported along `toBits` and `ofBits` of DER-184. The exact width of an injective letter code is cited from DER-184 and not stated again.

Step 5 (the least `b`). `clog2_le_iff`: `clog2 m ≤ b ↔ m ≤ 2 ^ b`. With `minSideBits X C s := clog2 (maxMult X C s)`, `side_record_min`: `(∃ side, SideRecovers X C s b side) ↔ minSideBits X C s ≤ b`. `below_min_fails`: if `0 < minSideBits X C s`, no side encoder recovers at `minSideBits X C s - 1` bits.

Step 6 (code count). `code_count_le_of_decoder`: if `dec (e x) = Q x` on `X` then `codeCount X Q ≤ codeCount X e`. `code_count_minimum`: some `e : α → γ` with a decoder attains `codeCount X Q`, and every decodable encoding into any `ζ` attains at least that many. `code_count_le_of_fibreConstant`: if `Q` is constant on the `e`-fibres of `X`, the same floor holds; the decoder is the choice-free first-match decoder `decodeFin` of DER-11.

Step 7 (decided fixtures). `cube_maxMult`: `maxMult cube ones id = 3`. `cube_minSideBits`: 2. `cube_two_bits`, `cube_one_bit_fails`: 2 bits recover and 1 bit does not. `cube_sum_zero_bits`: the sum itself needs 0 bits. `cube_fibre_not_total`: there are 8 profiles in all, `¬ 8 ≤ 2^2`, and 2 bits still recover; the bound is per fibre. `exhaustive_216`: `(tuples 2 3).length * (tuples 3 3).length = 216`, and on every pair `minSideBits` equals `bruteMin`. `demo002_query_decoded`, `demo002_identity_not_decodable`, `demo002_added_query_not_decodable`.

Step 8 (negative fixtures on hypotheses). `cube_unbounded_side_recovers`: with side values not bounded by `2^1`, the three-bit record is recovered; the bound on side values is used. `constant_encoding_undercounts`: the constant encoding attains 1 code against 4 for the sum and has no decoder; decodability is used.

## §3. Lean Correspondence

Module `SideRecordMinimum` in `fm/lean/Math/InformationTheory/SideRecordMinimum.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/side_record_minimum_verification.json`: the receipt records 38 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 26; propext: 12. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 38 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `side_record_iff`
- `side_record_lower_bound`
- `side_record_attained`
- `length_le_of_cover`
- `side_bits_iff`
- `clog2_le_iff`
- `side_record_min`
- `below_min_fails`
- `code_count_le_of_decoder`
- `code_count_minimum`
- `code_count_le_of_fibreConstant`
- `cube_maxMult`
- `cube_minSideBits`
- `cube_two_bits`
- `cube_one_bit_fails`
- `cube_sum_zero_bits`
- `cube_fibre_not_total`
- `exhaustive_216`
- `demo002_query_decoded`
- `demo002_identity_not_decodable`
- `demo002_added_query_not_decodable`
- `cube_unbounded_side_recovers`
- `constant_encoding_undercounts`
- `cover_needs_ND`

Supporting statements bound to the node: `firstIdx_spec`, `mem_of_getElem_eq_some`, `firstIdx_of_ND`, `ND_inj`, `mem_undup`, `ND_undup`, `mem_fibreList`, `mem_fibreVals`, `maxOver_le_iff`, `sideIndex_lt_mult`, `le_two_pow_self`, `clogSearch_spec`, `clogSearch_least`, `mem_undup_map`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01).

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `DER-26` (derives): imports ProfilePreorderAndGenerator and uses pigeonhole_inj_le for the per-fibre counting floor (length_le_of_cover).
- from `DER-184` (derives): imports Computation.BinaryCoding and uses toBits, ofBits, ofBits_lt, ofBits_toBits, toBits_ofBits, toBits_length for the bit-string form side_bits_iff; the exact letter-code width is cited, not stated again.
- from `DER-11` (derives): imports RetentionAndRefusal and uses decodeFin and fiber_const_implies_decodeFin_exact for code_count_le_of_fibreConstant.
- from `TFQ-0626` (extends_to): factorization_iff_fiber_constancy and joint_report_equality_iff already carry the legacy side_recovery_iff and profile_recoverable_iff; this node adds the cardinality bound; cited, not imported.
- from `DER-24` (extends_to): classCount4_le bounds the class count by the carrier size on a Nat prefix (Regime4 use via regimeClassCount4_le) and states no decodable-encoding floor; code_count_le_of_decoder states that floor on any finite list carrier; cited, not imported.

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only reconstruction of

- the CW repository at revision `15df75f8c153e30a7f5902447fef7e310ed10b2d`: `papers/002_institutions_that_can_know/institutions_that_can_know_monograph.md` section 3.2.2, Proposition 3, with `code/institutional_reasoning.py` (`minimum_fixed_side_bits`, `side_information_code`) and the 216-case test `test_side_bound_exhaustive_against_assignment_search`;
- PFP at revision `8050c66900899771766f33e8f5fdd200b7dd9120`: `papers/pfp/012_pfp_the_minimum_theorem/paper.md` section 3.A, consequences.

The source Proposition 3 is a prose argument with Python checks; the source's own Lean core carries only the separation step and says the cardinality bound is not a Lean theorem there. The module imports `ProfilePreorderAndGenerator` (DER-26), `Computation.BinaryCoding` (DER-184) and `RetentionAndRefusal` (DER-11).

Differences from the source, as recorded: a new derivation on a list carrier, which may be empty; side values as numbers below `2^b` with an `Option`-valued table, so no default profile is admitted; `⌈log2⌉` computed by a bounded search and characterised by `clog2_le_iff`; the 216 Python cases as one decided fixture; the PFP prose minimum stated as a theorem. The within-fibre index is in order of last occurrence where the source uses first occurrence; no theorem depends on the order.

Named modelling inputs (not Lean axioms), as listed in the module: `chosen_list_carrier`, `supplied_summary_and_profile`, `DecidableEq` on summary, profile and code types, `fixed_length_side_record`, `shared_codebook_unpriced`.

The edges from TFQ-0626 and DER-24 record statements that are cited and not imported.

## §6. Limits and What Is Not Claimed

- The side-record cost counts side bits only. The shared decoding table is built from the whole carrier and is not priced. A statement that priced the codebook could give a different minimum. Pricing it is OPEN.
- The side record has one fixed length for every source. Variable-length side records are not treated.
- This is a worst-case counting bound: `⌈log2⌉` of the largest number of distinct profiles in a fibre. It is not an entropy, not an expected length and not a rate. Shannon's source coding bound is not recovered in this node; entropy needs a real-number host, which is owed (OWE-59).
- The code-count minimum counts attained codes. It says nothing about the bit length of codes or the cost of decoding.
- OPEN/OWED, as recorded: pricing the codebook; variable-length or probabilistic side records.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.
