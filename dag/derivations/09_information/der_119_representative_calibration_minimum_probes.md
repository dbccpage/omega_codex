---
id: "DER-119"
code: "LGGR-REPRESENTATIVE-CALIBRATION-MINIMUM-PROBES"
title: "Representative Calibration: Completeness, Sharpness and Minimum Probe Count"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.RepresentativeCalibration"
lean_file: "fm/lean/Math/WitnessedDifference/RepresentativeCalibration.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_representative_calibration_verification.json"
parents:
  - "OWE-01"
  - "DER-69"
  - "TFQ-0589"
children:
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g10/tests/test_representative_calibration_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-119: Representative Calibration: Completeness, Sharpness and Minimum Probe Count

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: operational specification (calibration of a declared detector on declared classes). It is not an authority claim, not a statement that the specification is correct, and it says nothing about detectors that are not class-constant.

**The model.** Classes are a declared finite listing `classes : List (List Nat)`. A specification `spec` and a detector `det` are `Bool`-valued functions on `Nat`. `ClassConst classes f`: `f` is constant on each listed class. A probe list is `R : List Nat`. `Meets classes R`: every listed class contains a probe. `AgreeOn l spec det`: the two functions agree on every element of `l`. `Valid classes R`: for all class-constant `spec` and `det`, agreement on `R` forces agreement on every listed element.

**What is derived.**

1. Completeness: if spec and detector are class-constant and the probes meet every class, agreement on the probes gives agreement on every element of every class.
2. Converse: agreement on every listed element gives agreement on every probe that lies in some class.
3. Sharpness: for a class-constant spec and a listed class `miss` that no probe meets and that every other listed class is apart from, the detector that flips the spec exactly on `miss` is class-constant, agrees with the spec on all probes, and differs from it on an element of `miss`.
4. When distinct class values are apart and classes are nonempty, a probe list is valid iff it meets every class.
5. **The minimum.** Task: certify `det = spec` on every listed element, for every class-constant `det` (that is, `Valid classes R`). Comparison class: all probe lists `R : List Nat`. Cost measure: `R.length`. For position-wise disjoint, nonempty classes the minimum is `classes.length`, attained by the list of class heads.
6. Negative fixtures: overlapping classes, a repeated class, a detector that is not class-constant (§2, step 5).

## §2. Derivation

Step 1 (completeness and converse). `calibration_complete`: from `ClassConst classes spec`, `ClassConst classes det`, `Meets classes R` and `AgreeOn R spec det`, `∀ c ∈ classes, AgreeOn c spec det`. `calibration_converse`: from `∀ r ∈ R, ∃ c ∈ classes, r ∈ c` and agreement on every class, `AgreeOn R spec det`.

Step 2 (sharpness). `sharpness`: with `hs : ClassConst classes spec`, `hap : ∀ c ∈ classes, c ≠ miss → Apart c miss`, `miss ∈ classes`, `w ∈ miss` and no probe in `miss`:

    ClassConst classes (flipOn miss spec) ∧ AgreeOn R spec (flipOn miss spec) ∧ spec w ≠ flipOn miss spec w.

Step 3 (validity is meeting). `valid_iff_meets` (hypotheses `DistinctApart classes`, all classes nonempty): `Valid classes R ↔ Meets classes R`. `disj_apart`: position-wise disjointness `Disj` (a `List.Pairwise` on the class list) gives `DistinctApart`.

Step 4 (the minimum). `meets_length`: `Disj classes → Meets classes R → classes.length ≤ R.length`, by induction on the class list, using the module's own one-occurrence deletion because the core `List.erase` lemmas depend on `Classical.choice`. `heads_meets`: for nonempty classes the list of heads meets every class. `heads_length`: `(heads classes).length = classes.length`. `min_probes` (hypotheses `Disj classes`, all classes nonempty):

    Valid classes (heads classes) ∧ (heads classes).length = classes.length ∧ ∀ R, Valid classes R → classes.length ≤ R.length.

Step 5 (negative fixtures).

- `overlap_flip_not_constant`: for classes `[[1, 2], [2, 3]]`, flipping on `[1, 2]` breaks constancy on `[2, 3]`. Apartness is used in `sharpness`.
- `overlap_valid_not_meets`: `Valid [[1, 2], [2]] [1] ∧ ¬ Meets [[1, 2], [2]] [1]`. Apartness is used in `valid_iff_meets`.
- `repeated_legacy_disjoint`, `repeated_not_disjoint`, `repeated_one_probe`: the repeated class list `[[1], [1]]` satisfies `DistinctApart`, is not `Disj`, and one probe meets both entries, with `1 < 2`. Under the source's disjointness notion the number of classes is not a lower bound.
- `nonconstant_det_fails`: a detector that is not class-constant agrees with the spec on the probe and disagrees on the class.
- `fixture_det_differs`, `fixture_complete`, `fixture_sharp`, `fixture_min`: a decided three-class fixture in which the detector is a different function from the spec, agrees with it on every class, the sharpness flip is exhibited with one class missed, and the heads list of length 3 is valid.

## §3. Lean Correspondence

Module `WitnessedDifference.RepresentativeCalibration` in `fm/lean/Math/WitnessedDifference/RepresentativeCalibration.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_representative_calibration_verification.json`: the receipt records 28 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 19; none: 4; propext: 5. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 28 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `calibration_complete`
- `calibration_converse`
- `sharpness`
- `valid_iff_meets`
- `disj_apart`
- `meets_length`
- `heads_meets`
- `heads_length`
- `min_probes`
- `overlap_flip_not_constant`
- `overlap_valid_not_meets`
- `repeated_legacy_disjoint`
- `repeated_not_disjoint`
- `repeated_one_probe`
- `nonconstant_det_fails`
- `fixture_det_differs`
- `fixture_complete`
- `fixture_sharp`
- `fixture_min`

Supporting statements bound to the node: `mem_del`, `length_del`, `flip_const`, `flip_agree`, `flip_differs`, `valid_of_meets`, `meets_of_valid`, `headD_mem`, `fixture_hypotheses`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01).

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic; the declared class listing, Bool codomain and class-constancy are free admissions named in the statement.
- from `DER-69` (extends_to): sits beside the calibrated-linkage result of FunctionalClassification without importing it; adds representative-set calibration with a minimum probe count
- from `TFQ-0589` (extends_to): calibration of a declared detector is an operational reading in the same non-authority spirit as the observation ladder receipts; no import

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only reconstruction of LGGR at revision `0b026fac77076df047bcc77f2dfd6533d9e91f11`, `papers/190_authority_firewall_and_verification_limits/lean4/Calibration.lean` (`calibration_from_representatives`, `representatives_from_calibration`, `sharpness`, `example_complete`, `example_sharpness`); a byte-identical mirror in PFP at revision `8050c66900899771766f33e8f5fdd200b7dd9120`, `papers/non_pfp/011_authority_firewall_and_verification_limits/lean4/Calibration.lean` (the header says this was checked with `diff`); and the sentence "finite calibration completeness" in the PFP `wf41` workflow README. The header states that the definitions, the disjointness notion and every derivation are written anew, and that no axiom report is inherited from either source.

Differences from the source, as recorded: the counting statements use position-wise disjointness because the source notion accepts repeated classes; `sharpness` keeps a hypothesis that the source notion gives, so it covers every case the source covers; the source's `example_complete` compared `zeroSpec` with itself, and the fixture here does not; the source has no minimum, which is added here.

Named modelling inputs (not Lean axioms): classes are a declared finite listing over `Nat`, not derived from a mechanism; `Bool`-valued spec and detector; class-constancy of both is assumed as a hypothesis and never checked against a mechanism; decidable equality and membership on `Nat` lists.

The edges from DER-69 and TFQ-0589 record a neighbouring reading; there is no import.

## §6. Limits and What Is Not Claimed

- Elements outside every listed class are unconstrained (`fixture_det_differs` has a detector differing from the spec there).
- The minimum needs position-wise disjoint, nonempty classes. Without disjointness it fails (`repeated_one_probe`).
- The cost measure is the number of probes at unit weight. No probabilistic or cost-weighted version is stated.
- OPEN/OWED, as recorded: classes derived from a mechanism; detectors that are not `Bool`-valued; detectors that are not class-constant.
- Not claimed: that any actual detector is class-constant; that the specification is correct; any authority reading.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.
