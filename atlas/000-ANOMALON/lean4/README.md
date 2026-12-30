# Lean

All Anomalon Lean files, flat. `lake build` builds [AnomalonV000.lean](AnomalonV000.lean)
and the modules it imports, and `lake env lean AxiomAudit.lean` prints their axioms.

The files that `import Mathlib`, and [OnlineMemory.lean](OnlineMemory.lean), are
not in the build and do not compile. Their claims are marked `BROKEN_SOURCE` in
[the claim ledger](../paper_claim_ledger.md).

`lake build` also builds [Recovery.lean](Recovery.lean), the claims recovered from
the discussions. Their records and replay script were later removed; see
[recovered_mathematics](https://github.com/dbccpage/omega_codex/blob/a8b16d1340/atlas/000-ANOMALON/foundations/recovered_mathematics/RECOVERY_REPORT.md).
