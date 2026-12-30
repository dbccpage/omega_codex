# Lean

All Anomalon Lean files, flat. `lake build` builds [AnomalonV000.lean](AnomalonV000.lean)
and the modules it imports, and `lake env lean AxiomAudit.lean` prints their axioms.

The files that `import Mathlib`, and [OnlineMemory.lean](OnlineMemory.lean), are
not in the build and do not compile. Their claims are marked `BROKEN_SOURCE` in
[the claim ledger](../paper_claim_ledger.md).
