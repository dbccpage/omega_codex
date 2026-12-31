# Lean

All Anomalon Lean files, flat. Two Lake packages build them with Lean 4.35.0.

- `lake build` here builds [AnomalonV000.lean](AnomalonV000.lean), [OnlineMemory.lean](OnlineMemory.lean),
  [AuditRepairs.lean](AuditRepairs.lean) and [Recovery.lean](Recovery.lean) with the modules they import. No Mathlib.
- `lake exe cache get && lake build` in [mathlib](mathlib) builds the 28 files that import Mathlib v4.35.0,
  and [CoreFinsetBridge.lean](CoreFinsetBridge.lean), which derives a Mathlib file's main theorems from the core ones.

[AuditRepairs.lean](AuditRepairs.lean) holds the statements that replaced weaker, wrong or empty ones
in the [2026-12-30 audit](../docs/audit_001.md). [Recovery.lean](Recovery.lean) holds the claims recovered
from the discussions. Their records and replay script were later removed; see
[recovered_mathematics](https://github.com/dbccpage/omega_codex/blob/a8b16d1340/atlas/000-ANOMALON/foundations/recovered_mathematics/RECOVERY_REPORT.md).

## Owners of repeated results

| Core file, the owner | Mathlib file with the same results | Relation |
|---|---|---|
| Acquisition | MonotoneAcquisition | Main theorems derived in CoreFinsetBridge |
| Acquisition | OptimalCounterexampleAcquisition | Same statements over `Finset`, relation read by hand |
| GeneralGlobalization | AcyclicGlobalization | Same statements, relation read by hand |
| GeneralRepairAndGames | AdversarialRepair, ProtectedRepairCuts | Same statements, relation read by hand |
| ObstructionRealization | ObstructionHypergraphRealization | Same statements over `Finset`, relation read by hand |

## Not built

Six files are fragments. The definitions they use are in no revision of this repository, so they
cannot be compiled and nothing in the paper rests on them: HiddenFirstHitRepair.lean,
MinimumPhantomFreeLibraries.lean, OptimalAdaptiveAcquisition.lean,
OptimalEnergyInterfaceAcquisition.lean, QuantitativeGlobalization.lean and
RelationalTransferCalculus.lean.

LearningLawsFromRefutations.lean (target 039) holds only its `#print axioms` lines. It waits for the
full file and nothing in the paper rests on it.

Three files are scripts, run with `lake env lean` after a build: AxiomAudit.lean prints axioms,
CheckClaims.lean and CheckDuplicates.lean check the recovered claims.
