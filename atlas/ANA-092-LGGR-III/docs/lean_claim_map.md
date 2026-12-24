# Lean claim map — LGGR III

**Checked:** 2026-10-15\
**Project:** lean4, package LGGR3\
**Default build target:** LGGR3 (`Core.lean`)\
**Statement SHA-256:** `86ac847517cf8cd30719a6a63e1dd9b3c6689f1f9b8563edf6b38261b5212421`\
**Census source SHA-256:** `399991ab34b5c076efc99f81dc1973438c75fb3130ae1aab5cfbf8ab3459215a`\
**Toolchain/import receipt:** `leanprover/lean4:v4.35.0`; `lake-manifest.json` SHA-256 `f4f0b390203ca8bd6ab43e4397ba7132777218275771e315639a1fa3695a41a4`

The public Lean companion contains only the finite statements used by the thin
paper. It mechanizes the integer reindexing of factorized weights. It does not
formalize real exponentials or detector adequacy.

| paper claim | declaration | status | exact scope |
|---|---|---|---|
| C01 | LGGR3.defect | MECHANIZED | integer definition e_g - e_1 e_2 |
| C02 | LGGR3.defect_range | MECHANIZED | range membership under binary-input hypotheses |
| C03 | LGGR3.local_green_global_red | MECHANIZED | explicit triple (1,1,0) |
| C04 | LGGR3.global_sub_local_eq_defect_sum | MECHANIZED | finite lists of integer triples |
| C05 | LGGR3.binary_defect_cancellation | MECHANIZED | actual binary triples (0,1,1) and (1,1,0) have nonzero defects 1 and -1 with zero sum |
| C06 | LGGR3.phone_totals | MECHANIZED | fixed five-trace sample |
| C07 | LGGR3.factorized_integer_kernel_has_zero_residual | MECHANIZED | flattened integer boundary products have zero residual; real exponential kernel remains open |
| C08 | LGGR3.quotient_evaluator_constant | MECHANIZED | necessity only: a descended Boolean evaluator on arbitrary Setoid X is constant on each class; existence and uniqueness remain prose |
| C09 | LGGR3.quotient_evaluator_obstruction | MECHANIZED | universally quantified mixed-verdict pair on arbitrary Setoid X rules out every descended evaluator |
| C10 | LGGR3.six_roles | MECHANIZED-PARTIAL | checks the declared list has six entries; no semantics of the roles |
| C11 | LGGR3.observer_weights_can_change_a_score | MECHANIZED | integer witness for S_w(R)=wR |
| C12 | LGGR3.fixed_observation_preserves_defect | MECHANIZED | unchanged integer triple; equal triples are not equal observations |
| byte-order agreement | LGGR3.direct_agreement_iff | MECHANIZED | bigEndian a b = littleEndian a b iff a = b; Nat example, not a new claim id |
| byte-order repair | LGGR3.transport_repairs | MECHANIZED | littleEndian b a = bigEndian a b; byte swap, not a new claim id |
| C13 | — | PROSE | no cochain complex is introduced |
| C14 / PL-025-6 | — | PROSE / OPEN | no task-specific detector-adequacy theorem |
| C15 | — | N/A | related-work comparison only |
| PL-025-8 | — | PROSE / OPEN | real nonnegative exponential kernel is not mechanized |

## Current replay

The source files were copied byte-for-byte to a short temporary directory to
avoid the Windows path-length limit of the repository checkout, then checked
with:

    lake build
    lake env lean check_axioms.lean

The build completed successfully on 2026-12-15 with the pinned toolchain
`leanprover/lean4:v4.35.0`. The census produced fourteen theorem reports.
`LGGR3.direct_agreement_iff` depends on propext, Classical.choice, and
Quot.sound. `LGGR3.transport_repairs` depends on propext and Quot.sound.
Every other report is axiom-free or uses only propext and Quot.sound. No
theorem uses a custom axiom, sorry, or admit. The report date line remains
2026-10-15 because the package verifier pins that field.

The checked report is archived as `lean4/AXIOM_REPORT.txt` with SHA-256
`4120c7830c5cceb756967fd69d6738619f09042b123644c2eda2320fb074288d`.

The verifier also extracts every `LGGR3.*` handle from this map, the claim
ledger, and the machine-readable claim map, then asks Lean to resolve all of
them against `Core.lean`. `research/legacy_omnibus/` is not in this package.
No older omnibus module is imported by `Core.lean`.
