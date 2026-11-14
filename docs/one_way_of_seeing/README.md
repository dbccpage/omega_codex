# One Way of Seeing: OmegaCodex carrier

This folder records the phase work behind `lean4/OmegaCodex/{Core,Recovery,Bridge}.lean`
(145 theorems after the c38a5ff review repairs, core only, axioms restricted to `propext` and `Quot.sound`) and its
standard-library check `scripts/check_omega_codex_seam.py`.

The phase records follow this reading order: [audit](01_audit.md), [glossary](02_glossary.md),
[slices](seam_slices.md), [master chain](03_master_chain.md),
[module map](../../dag/derivations/06_wdp/der_83/evidence/04_module_map.md),
[DAG plan](05_dag_changes.md), and
[upstream map](../../dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md).
Their "planned" and "scheduled" tags describe the state
at the time each phase was written; the receipts in `docs/omega_codex_*_verification.json`
and the DAG are the current record.

## Relation to the WitnessedDifference S1–S8 modules

A second formalization of the same seam was merged first, as
`WitnessedDifference.{CountingCost,CountingFailure,ReadoutPlurality,BookkeepingObstruction,TwoMoves}`
(DAG nodes `DER-76`–`DER-82`, admissions `OWE-14`–`OWE-16`). The OmegaCodex carrier sits beside it:

| This folder | DAG node | Note |
|---|---|---|
| `OmegaCodex.Core` | `DER-83` | general declared sector lists, list-form dual bound |
| `OmegaCodex.Recovery` | `DER-84` | capacity bound, the two recovery moves over abstract capacity data |
| `OmegaCodex.Bridge` | `DER-85` | pair scalars `a + b√2`, readout non-selection, polarization |
| Move 1 (reciprocity) | `OWE-14` | shared with `WitnessedDifference.TwoMoves` (`reciprocity_admission`) |
| Move 2 (capacity conservation) | `OWE-15` | shared with `WitnessedDifference.TwoMoves` (`capacity_conservation_admission`) |
| `√2`-homogeneity of a readout | `OWE-17` | `sqrt2_homogeneity_admission`; distinct from the scalar-action admission `OWE-16` |

The phase records were written against snapshot `2236b54`, before that merge; their node ids
were renumbered to the table above when the two lines of work were joined.

## Checks

```bash
lake build OmegaCodex
python scripts/check_primitive_difference.py --module OmegaCodex.Core --verify-receipt
python scripts/check_primitive_difference.py --module OmegaCodex.Recovery --verify-receipt
python scripts/check_primitive_difference.py --module OmegaCodex.Bridge --verify-receipt
python scripts/check_omega_codex_seam.py
python -m unittest discover -s tests -p "test_omega_codex_seam.py" -v
```
