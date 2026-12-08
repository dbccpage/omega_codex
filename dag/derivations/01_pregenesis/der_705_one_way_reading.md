---
id: "DER-705"
code: "ONE-WAY-READING-AGAINST-NINE"
lean_module: "WitnessedDifference.OneWayReading"
lean_theorems:
  - "imp_o_w"
  - "imp_o_d"
  - "o_excludes_bs"
  - "oLoop_o"
  - "oLoop_not_a"
  - "d2_no_back"
  - "d2Bare_o"
  - "d2Merged_o"
  - "s2_back"
  - "nimp_o_a"
  - "nimp_o_bs"
  - "nimp_o_bc"
  - "nimp_o_bl"
  - "nimp_o_c"
  - "nimp_o_e"
  - "nimp_o_f"
  - "nimp_w_o"
  - "nimp_a_o"
  - "nimp_bs_o"
  - "nimp_bc_o"
  - "nimp_bl_o"
  - "nimp_c_o"
  - "nimp_d_o"
  - "nimp_e_o"
  - "nimp_f_o"
rust_oracle: "code/rust/checks/checks_g02/src/one_way_reading.rs"
test_tiers:
  unit: "code/rust/checks/checks_g02/tests/test_one_way_reading.rs"
  integration: "code/rust/checks/checks_g02/tests/test_one_way_reading.rs"
  e2e: "code/rust/checks/checks_g02/tests/test_one_way_reading.rs"
  mutation: "code/rust/checks/checks_g02/tests/test_one_way_reading.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-705: One-way reading against the nine readings

- **Statement** The directed one-way reading `O` (designated edge from `a` to `b` and not `b` to `a`) implies `W` and `D` (`imp_o_w`, `imp_o_d`) and excludes symmetry reading `Bs` across every setting (`o_excludes_bs`). Across all sixteen non-implication pairs (`nimp_o_*`, `nimp_*_o`), `O` separates in both directions from `A`, `Bs`, `Bc`, `Bl`, `C`, `E`, and `F`.

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` (`OWE-01`) together with the nine readings and finite fixture carriers of `DER-103` (`oLoop`, `d2Bare`, `d2Merged`, `s2Bare`, `s2Protected`, `unitBare`, `unitFull`, `boolEmpty`).

- **Discharges / Extends** Discharges `OWE-3197`–`OWE-3199`, `OWE-3201`–`OWE-3216`, and `OWE-3261` cleanly alongside `DER-103`, connecting to rebuild equivalence in `DER-706`.

- **Counterexamples / Excluded Scope** Sixteen bidirectional fixture countermodels separate `O` from `A`, `Bs`, `Bc`, `Bl`, `C`, `E`, and `F`; in particular `oLoop` satisfies `O` while failing `A` (`oLoop_o`, `oLoop_not_a`), and `s2Bare` satisfies `Bs` while failing `O`. Does not resolve the four OPEN `Bl` cells (`OWE-44`) or establish a tenth matrix column.

- **Lean / Rust / Receipt Pointers** [OneWayReading Lean](../../../fm/lean/AnomalonCosmos/WitnessedDifference/OneWayReading.lean) · [Lean receipt](evidence/lean_receipts/wdp_one_way_reading_verification.json) · [Rust one-way reading](../../../code/rust/checks/checks_g02/one_way_reading.rs) · [Rust one-way reading tests](../../../code/rust/checks/checks_g02/tests/test_one_way_reading.rs)

countermodel: The fixture `oLoop` satisfies `O` (no reverse edge from `b` to `a`) while failing irreflexivity `A` (`oLoop_o`, `oLoop_not_a`), and symmetric `s2Bare` satisfies `Bs` while failing `O` (`o_excludes_bs`).

obstructs: One-way edge reading `O` cannot be collapsed into irreflexive reading `A` or symmetric reading `Bs`, nor infer global `Bl` cells (`OWE-44`).

## §1. Mathematical Statement

In fm/lean/WitnessedDifference/OneWayReading.lean (section B of lean4/Handoffs/InvolutionPrimitive/WirPrimitiveChecks.lean, the check file of the referee answer dag/derivations/01_pregenesis/involution_primitive/WIR_PRIMITIVE_ANSWER_fable.md of 2026-11-11, taken over with the same arguments; formal distinctions only, none an operational specification or a performed witnessing). O says the designated edge runs from a to b and not back. O implies W and D (imp_o_w, imp_o_d). O excludes Bs on every setting (o_excludes_bs). Fixture lemmas record the carriers (oLoop_o, oLoop_not_a, d2_no_back, d2Bare_o, d2Merged_o, s2_back). Sixteen countermodels separate O from A, Bs, Bc, Bl, C, E and F in both directions (nimp_o_a, nimp_o_bs, nimp_o_bc, nimp_o_bl, nimp_o_c, nimp_o_e, nimp_o_f, nimp_w_o, nimp_a_o, nimp_bs_o, nimp_bc_o, nimp_bl_o, nimp_c_o, nimp_d_o, nimp_e_o, nimp_f_o). The fixtures oLoop, d2Bare, d2Merged, s2Bare, s2Protected, unitBare, unitFull and boolEmpty are the carriers of those countermodels. Admissions: S0_lean_core_host, and the nine readings of DER-103. This node discharges OWE-3197, OWE-3198, OWE-3199, OWE-3201 through OWE-3216, and OWE-3261.

## §2. Formal Proof Correspondence

From the receipt `dag/derivations/01_pregenesis/evidence/lean_receipts/wdp_one_way_reading_verification.json`, toolchain leanprover/lean4:v4.33.0. `imp_o_w`, `imp_o_d` and `o_excludes_bs` use no axioms. The other 22 theorems use `propext`. No `Quot.sound` and no `Classical.choice`.

## §3. Computational Complexity / Mechanics

`one_way_cell_census` in `code/rust/checks/checks_g02/src/one_way_reading.rs` checks two things. On every relation on Fin 2 with endpoints 0 and 1 and empty stores, O implies W, O implies distinct endpoints, and O excludes symmetry. On the named fixtures, each of the sixteen countermodel patterns holds. The test `one_way_reading_census_on_the_named_fixtures` asserts that census. The same file is cited for every test tier. There is no separate mutation suite. The Fin 2 sweep is a sample of that comparison class. It is not a minimum, and it does not replace the Lean quantifiers over every setting.

## §4. Falsification Criteria / Negative Controls

Not claimed: a tenth column of the matrix kind / cell_sound of DER-103; a decision of the four OPEN cells into Bl (OWE-44); the near-duplicate rebuild characterization OWE-3976; any minimum (no comparison class and no cost measure is fixed). A fixture on which a named countermodel pattern fails, or a Fin 2 relation on which O holds and W, distinctness, or exclusion of symmetry fails, would fail the finite check. That sample is not a minimum.
