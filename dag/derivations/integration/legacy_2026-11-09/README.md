# Reading the legacy claim registry

The [claim registry](claim_registry.json) is a historical mapping at its recorded
source revisions. Its verdicts describe integration dispositions; an
`INTEGRATE_*` verdict alone is not a completion receipt, and `SKIP` does not mean
that the source has no conceptual or historical value.

## Retained conceptual provenance

| Registry entry | Companion record | Current use |
| --- | --- | --- |
| `L57-research-13/notes-mark-peirce` | [Mark I, Mark II, and witness before identification](../../../../atlas/archive/010_mark_i_mark_ii_witness/README.md); [machine-readable provenance](../../../../atlas/archive/010_mark_i_mark_ii_witness/original/provenance.json) | Retains the original Mark I/Mark II note, corrections, and open question at the author's request on 2026-11-13. Conceptual provenance only; no theorem or proof obligation is discharged. |

The combined entry's original `SKIP`, `prose_only` classification, verifier
status, and rationale remain intact. The companion preserves the Mark I/Mark II
source and explains its limits; it does not promote the accompanying Peirce
comparison to a formal claim. Its DAG links are documentation references only.
