---
id: "DER-330"
code: "ASS-EXCHANGE-CHARACTER-SIGN-NOT-FORCED"
title: "Characters of the Two-Point Exchange: Exactly Trivial and Sign; the Sign Follows Only from Supplied Nontriviality, and Relative Labels Need a Basepoint"
stage: "01_pregenesis"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
uuid: "7d9e795e-fd14-585f-818a-19bcfa53c9e4"
spine_rung: "2"
dag_layer: "1_PRE_SEAL_MARK_AND_TORSOR"
parents:
  - "OWE-01"
  - "DER-02"
  - "DER-01"
  - "DER-174"
children:
  - "OWE-110"
  - "DER-261"
ledger_rows:
  - "N04"
  - "N08"
lean_module: "WitnessedDifference.ExchangeSignCharacter"
lean_file: "fm/lean/Math/WitnessedDifference/ExchangeSignCharacter.lean"
receipt: "dag/derivations/01_pregenesis/evidence_lean_receipts_wdp_exchange_sign_character_verification.json"
lean_theorems:
  - "toInt_mul"
  - "character_classification"
  - "trivial_and_sign_are_characters"
  - "ExchangeCharacter.ext"
  - "character_eq_trivial_or_sign"
  - "trivial_ne_sign"
  - "exactly_two_characters"
  - "characterIndex_lt_two"
  - "indexCharacter_characterIndex"
  - "characterIndex_indexCharacter"
  - "characterIndex_injective"
  - "characterIndex_eq_one_iff_nontrivial"
  - "der174_character_has_exchange_character"
  - "character_laws_do_not_force_nontrivial"
  - "nontrivial_exchange_is_negative"
  - "nontrivial_character_unique"
  - "nontrivial_exchange_toInt"
  - "operational_nontrivial_iff_faithful"
  - "operational_nontrivial_iff_labels_separate"
  - "sign_exchange_relative"
  - "sign_global_basepoint_flip"
  - "sign_relative_is_label"
  - "relative_label_classification"
  - "relative_label_unique_after_basepoint"
  - "falsePositive_isRelativeLabel"
  - "falseNegative_isRelativeLabel"
  - "falsePositive_ne_falseNegative"
  - "global_neg_preserves_relative"
  - "three_cycle_is_not_involution"
  - "three_involution_has_fixed_point"
  - "no_free_three_involution"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g08/bin/check_exchange_sign_character.rs"
  - "code/rust/checks/checks_g08/tests/test_check_exchange_sign_character.rs"
  - "code/rust/checks/checks_g08/tests/test_exchange_sign_character_mutations.rs"
  - "code/rust/checks/checks_g02/tests/test_gated_execution.rs"
  - "code/rust/tests/spine/distinction.rs"
rust_oracle: "code/rust/math/information_theory/distinction.rs"
test_tiers:
  unit: "code/rust/tests/spine/distinction.rs"
  integration: "code/rust/tests/spine/distinction.rs"
  e2e: "code/rust/tests/spine/distinction.rs"
  mutation: "code/rust/checks/checks_g08/tests/test_exchange_sign_character_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-330: Characters of the Two-Point Exchange: Exactly Trivial and Sign; the Sign Follows Only from Supplied Nontriviality, and Relative Labels Need a Basepoint

- **Statement** Every multiplicatively normalized character of the 2-element exchange group is either trivial or the sign character (`character_eq_trivial_or_sign`, `exactly_two_characters`). The character axioms alone do not force nontriviality (`character_laws_do_not_force_nontrivial`); sign `-1` holds iff operational nontriviality / faithfulness is supplied (`operational_nontrivial_iff_faithful`). Without a basepoint choice, `falsePositive` and `falseNegative` are exchanged by global sign flip (`relative_label_unique_after_basepoint`, `global_neg_preserves_relative`), and on 3 elements every involution has a fixed point (`no_free_three_involution`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` (`OWE-01`), extending `DER-01`, `DER-02`, and `DER-174`. Holds on finite 2-point exchange actions (`Int` character values `1`, `-1`) with supplied operational nontriviality or basepoint when distinguishing signs.

- **Discharges / Extends** Classifies `C2` exchange characters completely while isolating what character laws omit: nontriviality must be witnessed operationally, and sign labels require a basepoint (`DER-261`, `OWE-110`).

- **Counterexamples / Excluded Scope** The trivial character `(1, 1)` satisfies all multiplicative character laws with no sign reversal (`character_laws_do_not_force_nontrivial`), and inverting global sign swaps `falsePositive` with `falseNegative` whenever no basepoint is declared (`sign_global_basepoint_flip`).

- **Lean / Rust / Receipt Pointers** [ExchangeSignCharacter Lean](../../../fm/lean/Math/WitnessedDifference/ExchangeSignCharacter.lean) · [Lean receipt](evidence_lean_receipts_wdp_exchange_sign_character_verification.json) · [Rust primitive check](../../../code/rust/checks/checks_g02/bin/check_primitive_difference.rs) · [Rust mutation tests](../../../code/rust/checks/checks_g08/tests/test_exchange_sign_character_mutations.rs) · [Rust spine distinction tests](../../../code/rust/tests/spine/distinction.rs)

countermodel: The trivial character sending both elements of `C2` to `+1` obeys all group-homomorphism laws while leaving the exchange indistinguishable from identity (`character_laws_do_not_force_nontrivial`), and a 3-point involution always fixes at least one vertex (`no_free_three_involution`).

obstructs: Character laws alone cannot force a sign `-1` exchange character or fix relative labels without a supplied nontriviality term and basepoint choice.

## §1. Mathematical Statement

### 1.1 Scope, source and layer

Node `DER-330` (`ASS-EXCHANGE-CHARACTER-SIGN-NOT-FORCED`), bucket `DERIVED`, status `LEAN4_AND_PYTHON_VERIFIED`, DAG layer `1_PRE_SEAL_MARK_AND_TORSOR`. In `../08_spine/codex_spine.md` it is a derived node of rung 2 (Distinction).

- **Layer of the claim**: formal distinctions over declared two-element carriers; none is an operational specification or a performed witnessing, and none is a statement about a physical system, a fermion or an experiment.
- **Source**: Core-only reconstruction of part of 19L57G1 at revision `217130a61a1c591d42f746f7508ffa27b6f7b03b`, file `research/admission_sign_shadow/lean/AdmissionSignShadow/Core.lean`, claim ledger entries ASS-01 to ASS-03, restated on the C2 torsor of DER-02 in place of the source's own carrier. The module imports `TorsorAndOperations` (DER-02) and `FiniteToContinuum.FiniteCyclicDuality` (DER-174).

### 1.2 Statement as registered in the DAG

The statement field of the node in `dag/derivation_dag.json`, verbatim:

> In fm/lean/Math/WitnessedDifference/ExchangeSignCharacter.lean (a core-only reconstruction of part of 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, file research/admission_sign_shadow/lean/AdmissionSignShadow/Core.lean, claim ledger entries ASS-01 to ASS-03; restated on the C2 torsor of DER-02 instead of the source's own carrier; formal distinctions over declared two-element carriers, none an operational specification or a performed witnessing, and none a statement about a physical system, a fermion or an experiment). An exchange character is a map from the DER-02 group (C2, c2Mul) to the polarities {positive, negative} that sends e to positive and products to products. There are exactly two, the trivial character and the sign (character_classification, trivial_and_sign_are_characters), as elements of the structure every character equals one of the two and the two differ, so ExchangeCharacter has exactly two elements (ExchangeCharacter.ext, by funext and proof irrelevance; character_eq_trivial_or_sign, trivial_ne_sign, exactly_two_characters); at N = 2 these are the two DER-174 index pairings: the index (0 for trivial, 1 for sign) is a bijection onto the indices below 2, index 1 is exactly operational nontriviality, and every DER-174 character of Z/2 is the index pairing of one exchange character through character_is_index (characterIndex_lt_two, indexCharacter_characterIndex, characterIndex_indexCharacter, characterIndex_injective, characterIndex_eq_one_iff_nontrivial, der174_character_has_exchange_character); and the character laws allow the trivial one (character_laws_do_not_force_nontrivial). If operational nontriviality (the exchange r is not sent to positive) is supplied, r is sent to negative, the character is the sign, and the integer calibration gives -1 (nontrivial_exchange_is_negative, nontrivial_character_unique, nontrivial_exchange_toInt, with toInt_mul). Operational nontriviality is equivalent to faithfulness of the character, through DER-02 c2_faithful_injective (operational_nontrivial_iff_faithful), and, for every basepoint, to the value of the counterpart relative to the basepoint differing from the value of the basepoint, where relative values are the character of c2Displacement (operational_nontrivial_iff_labels_separate). A relative label on Bool (the counterpart negates the label) is one of at most two (relative_label_classification), both exist and differ (falsePositive_isRelativeLabel, falseNegative_isRelativeLabel, falsePositive_ne_falseNegative), the value positive at false fixes it (relative_label_unique_after_basepoint), and global negation preserves the property (global_neg_preserves_relative); the sign read from either basepoint is such a label, and the two readings differ by global negation (sign_exchange_relative, sign_relative_is_label, sign_global_basepoint_flip). The two equivalences relate two readings of one supplied character; they are not evidence that nontriviality has been witnessed. No theorem of the module uses the multiplicativity field: on these carriers the identity law alone fixes the two maps. Finite computation in scripts/check_exchange_sign_character.py, independent of Lean: all 4 maps from C2 to {+1, -1} give exactly the trivial and the sign character (the identity law alone gives the same two), nontriviality agrees with injectivity and with label separation at both basepoints, all 4 maps from Bool to {+1, -1} give exactly 2 relative labels related by negation and 1 after the basepoint value, and no fixed-point-free involution of three points exists. Not restated because already in the repository: the free transitive action and the unique displacement (DER-02), the additive classification of characters of Z/N (DER-174 character_is_index, used here at N = 2), the involution and fixed-point freeness of the counterpart (DER-01 counterpart_involution, counterpart_ne). Also carried from the source, since no module of the repository states it: on three points a rotation is not an involution, every involution has a fixed point, and no fixed-point-free involution exists (three_cycle_is_not_involution, three_involution_has_fixed_point, no_free_three_involution). Admissions: S0_lean_core_host and the DER-02 carrier; operational nontriviality and a basepoint value enter only as hypotheses; toInt is a chosen calibration. OPEN/OWED, not carried: a source inside the Codex for operational nontriviality, that is, a connector from an observation independent of the character (ASS-11 of the source keeps the end-to-end connector open; recorded as the open obligation OWE-110, which this node motivates and does not require); the occurrence count, the count calibration, the pair correspondence and the mixing readouts of the same source file; any statement about a double cover with loops.

### 1.3 What is supplied

Admissions named on the node and the owed node that provides each (admissions catalog of the DAG):

- `S0_lean_core_host`, provided by `OWE-01` (Constructive Type-Theoretic Host Substrate (S0)).

Supplied in the statements themselves, without a catalog key:

- The DER-02 carrier: the group `(C2, c2Mul)` with elements `e`, `r`, and the displacement `c2Displacement` on `Bool`.
- Operational nontriviality (the exchange `r` is not sent to `positive`), which enters only as a hypothesis.
- A basepoint value (`label false = positive`), which enters only as a hypothesis.
- `toInt`, a chosen calibration of the two polarities as `1` and `-1`.

### 1.4 Definitions

- `Polarity` has two values, `positive` and `negative`, with `mul`, `neg` and `toInt`.
- An `ExchangeCharacter` is a map `C2 → Polarity` with `map e = positive` (identity law) and `map (c2Mul a b) = mul (map a) (map b)` (multiplicativity).
- `trivialCharacter` sends both elements to `positive`; `signCharacter` sends `r` to `negative`.
- `OperationalNontrivial c := c.map r ≠ positive`.
- `characterIndex c` is 0 or 1 according to `c.map r`; `indexCharacter k` is the trivial character for even `k` and the sign otherwise.
- `relativeValue c base x := c.map (c2Displacement base x)`.
- `IsRelativeLabel label := ∀ x, label (counterpart x) = neg (label x)` for `label : Bool → Polarity`; `falsePositive` and `falseNegative` are the two such tables.
- `ThreeHistory` is a three-element type with the rotation `rotateThree`.

### 1.5 Results

1. **Exactly two characters.** Every exchange character agrees pointwise with the trivial one or with the sign (`character_classification`, `trivial_and_sign_are_characters`). As elements of the structure: every character equals one of the two, the two differ, and so `ExchangeCharacter` has exactly two elements (`ExchangeCharacter.ext`, `character_eq_trivial_or_sign`, `trivial_ne_sign`, `exactly_two_characters`).
2. **Agreement with DER-174 at N = 2.** The index is a bijection onto the indices below 2, index 1 is exactly operational nontriviality, and every DER-174 character of Z/2 is the index pairing of one exchange character (`characterIndex_lt_two`, `indexCharacter_characterIndex`, `characterIndex_indexCharacter`, `characterIndex_injective`, `characterIndex_eq_one_iff_nontrivial`, `der174_character_has_exchange_character`).
3. **The laws allow the trivial character.** `¬ OperationalNontrivial trivialCharacter` (`character_laws_do_not_force_nontrivial`).
4. **The sign follows from supplied nontriviality.** If operational nontriviality is supplied, `r` is sent to `negative`, the character is the sign, and the integer calibration gives `-1` (`nontrivial_exchange_is_negative`, `nontrivial_character_unique`, `nontrivial_exchange_toInt`, with `toInt_mul`).
5. **Two readings of one supplied character.** Operational nontriviality is equivalent to faithfulness of the character, through `c2_faithful_injective` of DER-02 (`operational_nontrivial_iff_faithful`), and, for every basepoint, to the relative value of the counterpart differing from the relative value of the basepoint (`operational_nontrivial_iff_labels_separate`).
6. **Relative labels need a basepoint.** A relative label on `Bool` is one of at most two (`relative_label_classification`); both exist and differ (`falsePositive_isRelativeLabel`, `falseNegative_isRelativeLabel`, `falsePositive_ne_falseNegative`); the value `positive` at `false` fixes it (`relative_label_unique_after_basepoint`); global negation preserves the property (`global_neg_preserves_relative`). The sign read from either basepoint is such a label, and the two readings differ by global negation (`sign_exchange_relative`, `sign_relative_is_label`, `sign_global_basepoint_flip`).
7. **Three points, carried from the source.** A rotation of three points is not an involution, every involution of three points has a fixed point, and no fixed-point-free involution exists (`three_cycle_is_not_involution`, `three_involution_has_fixed_point`, `no_free_three_involution`).

### 1.6 What is forced and what is admitted

**Forced, given the admissions.** Given the DER-02 carrier and the character laws: there are exactly two characters, and the laws do not select between them. The value `negative` at the exchange is forced only after operational nontriviality is supplied. A relative label is fixed only after a basepoint value is supplied. The DAG statement records one more fact about the module: no theorem uses the multiplicativity field; on these carriers the identity law alone fixes the two maps.

**Admitted.** The DER-02 carrier, operational nontriviality, the basepoint value and the calibration `toInt`. The two equivalences of item 5 relate two readings of one supplied character; they are not evidence that nontriviality has been witnessed.

### 1.7 What this node does not show

- **Scope of DER-330:** a source inside the Codex for operational nontriviality, that is, a connector from an observation independent of the character. ASS-11 of the source keeps the end-to-end connector open; DER-330 motivates OWE-110. DER-16101 subsequently discharged OWE-110 for two calibrated port counts.
- Not carried from the same source file: the occurrence count, the count calibration, the pair correspondence and the mixing readouts.
- No statement about a double cover with loops.
- No statement about a physical system. The value `-1` is the image of `negative` under the chosen calibration.
- Not restated because already in the repository: the free transitive action and the unique displacement (DER-02); the additive classification of characters of Z/N (DER-174 `character_is_index`, used here at N = 2); the involution and fixed-point freeness of the counterpart (DER-01 `counterpart_involution`, `counterpart_ne`).
- No minimum is claimed.

## §2. Formal Proof Correspondence

### 2.1 Module and receipt

- **Module**: `WitnessedDifference.ExchangeSignCharacter`, file `fm/lean/Math/WitnessedDifference/ExchangeSignCharacter.lean`.
- **Imports**: `TorsorAndOperations`, `FiniteToContinuum.FiniteCyclicDuality`. No Mathlib.
- **Receipt**: `dag/derivations/01_pregenesis/evidence_lean_receipts_wdp_exchange_sign_character_verification.json`, `verified: true`, toolchain `leanprover/lean4:v4.33.0`.
- **Source hash in the receipt**: `7347957bfa1f1397c21a7e3343966423d48ec41464186de305dd7859672eaed2` (equal to the SHA-256 of the file when this paper was written).
- **Theorems**: the receipt checks 31 theorems of the module; 31 are bound to this node in the DAG.

### 2.2 Main statements, quoted from the Lean source

The statements below are copied from the module, up to the `:=` that begins each proof.

```lean
theorem character_classification (c : ExchangeCharacter) :
    (∀ g, c.map g = trivialCharacter.map g) ∨
      (∀ g, c.map g = signCharacter.map g)

theorem exactly_two_characters :
    ∃ a b : ExchangeCharacter, a ≠ b ∧ ∀ c, c = a ∨ c = b

theorem character_laws_do_not_force_nontrivial :
    ¬ OperationalNontrivial trivialCharacter

theorem nontrivial_exchange_is_negative (c : ExchangeCharacter)
    (h : OperationalNontrivial c) : c.map .r = .negative

theorem operational_nontrivial_iff_faithful (c : ExchangeCharacter) :
    OperationalNontrivial c ↔ ∀ a b, c.map a = c.map b → a = b

theorem operational_nontrivial_iff_labels_separate (c : ExchangeCharacter) (base : Bool) :
    OperationalNontrivial c ↔
      relativeValue c base (counterpart base) ≠ relativeValue c base base

theorem relative_label_classification (label : Bool → Polarity)
    (hrel : IsRelativeLabel label) :
    (∀ x, label x = falsePositive x) ∨
      (∀ x, label x = falseNegative x)

theorem relative_label_unique_after_basepoint (label : Bool → Polarity)
    (hrel : IsRelativeLabel label) (hbase : label false = .positive) :
    ∀ x, label x = falsePositive x

theorem no_free_three_involution :
    ¬ ∃ f : ThreeHistory → ThreeHistory, (∀ h, f (f h) = h) ∧ (∀ h, f h ≠ h)
```

### 2.3 Axiom dependencies as recorded in the receipt

Allowed axioms for the module in the receipt: `Quot.sound`, `propext`. The receipt lists, for each theorem, the axioms its proof term depends on. No theorem bound to this node depends on `Classical.choice` or `sorryAx`.

- **No axioms** (24): `toInt_mul`, `character_classification`, `trivial_and_sign_are_characters`, `trivial_ne_sign`, `characterIndex_lt_two`, `characterIndex_eq_one_iff_nontrivial`, `character_laws_do_not_force_nontrivial`, `nontrivial_exchange_is_negative`, `nontrivial_character_unique`, `nontrivial_exchange_toInt`, `operational_nontrivial_iff_faithful`, `operational_nontrivial_iff_labels_separate`, `sign_exchange_relative`, `sign_global_basepoint_flip`, `sign_relative_is_label`, `relative_label_classification`, `relative_label_unique_after_basepoint`, `falsePositive_isRelativeLabel`, `falseNegative_isRelativeLabel`, `falsePositive_ne_falseNegative`, `global_neg_preserves_relative`, `three_cycle_is_not_involution`, `three_involution_has_fixed_point`, `no_free_three_involution`
- **`Quot.sound`** (5): `ExchangeCharacter.ext`, `character_eq_trivial_or_sign`, `exactly_two_characters`, `indexCharacter_characterIndex`, `characterIndex_injective`
- **`Quot.sound`, `propext`** (1): `der174_character_has_exchange_character`
- **`propext`** (1): `characterIndex_indexCharacter`

## §3. Computational Complexity / Mechanics

### 3.1 Checks bound to this node in the DAG

- `scripts/check_primitive_difference.py`: builds the scoped Lean module with the pinned toolchain and records every theorem's axiom dependencies; it produces the receipt of §2.
- `scripts/check_exchange_sign_character.py`: finite computation, standard library only, independent of the Lean module (see §4.2).
- `tests/test_check_exchange_sign_character.py`: unit tests of the finite-computation script of the same name.
- `tests/test_exchange_sign_character_mutations.py`: statement mutations of the Lean module; each mutant must fail to compile. Gated by `OMEGA_TEST_LEAN_MUTATIONS=1`.
- `tests/test_gated_execution.py`: execution evidence for environment-gated checks: a skipped mutation suite must not be reported as executed.

The Python checks use the standard library only. The Lean statements are checked by the Lean kernel; the finite computations, where present, are exhaustive over the finite sets they state, in exact integer or Boolean arithmetic.

### 3.2 Harness fields of the front matter

`scripts/audit_wdp_derivation_papers.py` requires every paper in this directory to name a `python_oracle` under `code/python/` and four `test_tiers`. The fields above name the shared harness that sibling papers of this stage use (`code/python/src/wdp/genesis_and_sn.py` and its tiers). That harness does not compute any statement of this node: a search of `code/` for the module name `ExchangeSignCharacter` finds nothing. The checks that bear on this node are those of 3.1 and the receipt of §2.

## §4. Falsification Criteria / Negative Controls

### 4.1 Falsification boundary

The receipt records the SHA-256 of the source file, the toolchain and the axioms of each theorem. The node's Lean claim fails if a bound theorem is removed or renamed, if its statement no longer compiles, or if it acquires an axiom outside `Quot.sound`, `propext`. A statement mutation that still compiles means the theorem did not carry the content this paper attributes to it. Passing checks support the statements of §1.5 in the declared setting and nothing in §1.7.

### 4.2 Negative controls and countermodels

- `character_laws_do_not_force_nontrivial` is the control on reading the sign off the laws.
- `falsePositive_ne_falseNegative` with `relative_label_classification` is the control on reading a label without a basepoint.
- Finite computation independent of Lean: `scripts/check_exchange_sign_character.py` enumerates all 4 maps from C2 to {+1, -1} and all 4 maps from Bool to {+1, -1}; it finds exactly the trivial and the sign character (the identity law alone gives the same two), 2 relative labels related by negation and 1 after the basepoint value, and no fixed-point-free involution of three points (tested by `tests/test_check_exchange_sign_character.py`; `tests/test_gated_execution.py` requires that an environment-gated mutation suite that was skipped is not reported as executed, and reads this node's mutation receipt as one of its cases).
- Statement mutations: `tests/test_exchange_sign_character_mutations.py`; each mutant must fail to compile.

### 4.3 DAG edges

Parents (edges into this node):

- `OWE-01` (requires_admission; OWED): Constructive Type-Theoretic Host Substrate (S0). Lean 4.33 core is the host logic (S0_lean_core_host).
- `DER-02` (derives; DERIVED): Two-Position Relation Census, C2 Torsor Displacement, and Closure/Merger Algebra. imports TorsorAndOperations and uses C2, c2Mul, c2Displacement and c2_faithful_injective: characters are maps on the DER-02 group and relative values are characters of the displacement
- `DER-01` (derives; DERIVED): Primitive Difference, Soundness Equivalence, and Two-Slot Counterpart Involution. uses counterpart of PrimitiveDifference in the relative labels; difference enters through c2Displacement; DER-01 counterpart_involution and counterpart_ne carry the source's exchange laws
- `DER-174` (derives; DERIVED): Finite Cyclic Duality: Additive Characters of Z/N and of Z/N1 x Z/N2 Correspond to Index Pairings, and Characters Separate Points. imports FiniteToContinuum.FiniteCyclicDuality and uses Character, ofIndex and character_is_index at N = 2 (der174_character_has_exchange_character)

Children (edges out of this node):

- `OWE-110` (motivates_bridge; OWED): Operational bridge for the exchange sign: an observation that does not contain the character determines which character it realises. the classification leaves open which character an observation realises; the equivalences of DER-330 read one supplied character.
- `DER-261` (extends_to; DERIVED): CAR and Jordan-Wigner Parity for Every Number of Modes on Pauli Strings, with Stringless and Superselection Countermodels and the Star-Graph Exchange Sign. ExchangeSignCharacter classifies the two exchange characters on a two-point carrier; star_exchange computes the sign character's value -1 for a CAR exchange on a tree graph; cited, not imported.
