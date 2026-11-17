# DER-705 · One-way reading against the nine readings

## Statement

In lean4/WitnessedDifference/OneWayReading.lean (section B of lean4/Handoffs/InvolutionPrimitive/WirPrimitiveChecks.lean, the check file of the referee answer dag/derivations/01_pregenesis/involution_primitive/WIR_PRIMITIVE_ANSWER_fable.md of 2026-11-11, taken over with the same arguments; formal distinctions only, none an operational specification or a performed witnessing). O says the designated edge runs from a to b and not back. O implies W and D (imp_o_w, imp_o_d). O excludes Bs on every setting (o_excludes_bs). Sixteen countermodels separate O from A, Bs, Bc, Bl, C, E and F in both directions (nimp_o_a, nimp_o_bs, nimp_o_bc, nimp_o_bl, nimp_o_c, nimp_o_e, nimp_o_f, nimp_w_o, nimp_a_o, nimp_bs_o, nimp_bc_o, nimp_bl_o, nimp_c_o, nimp_d_o, nimp_e_o, nimp_f_o). The fixtures oLoop, d2Bare, d2Merged, s2Bare, s2Protected, unitBare, unitFull and boolEmpty are the carriers of those countermodels. Admissions: S0_lean_core_host, and the nine readings of DER-103. Not claimed: a tenth column of the matrix kind / cell_sound of DER-103; a decision of the four OPEN cells into Bl (OWE-44); the near-duplicate rebuild characterization OWE-3976; any minimum (no comparison class and no cost measure is fixed). This node discharges OWE-3197, OWE-3198, OWE-3199, OWE-3201 through OWE-3216, and OWE-3261.

## Axiom dependencies

From the receipt `dag/derivations/01_pregenesis/lean_receipts/wdp_one_way_reading_verification.json`, toolchain leanprover/lean4:v4.33.0. `imp_o_w`, `imp_o_d` and `o_excludes_bs` use no axioms. The other 22 theorems use `propext`. No `Quot.sound` and no `Classical.choice`.

## Finite check

`one_way_cell_census` in `code/rust/checks/checks_g02/src/one_way_reading.rs` checks two things. On every relation on Fin 2 with endpoints 0 and 1 and empty stores, O implies W, O implies distinct endpoints, and O excludes symmetry. On the named fixtures, each of the sixteen countermodel patterns holds. The Fin 2 sweep is a sample of that comparison class. It is not a minimum, and it does not replace the Lean quantifiers over every setting.
