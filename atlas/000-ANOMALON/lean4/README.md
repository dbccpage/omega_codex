# Lean

All Anomalon Lean files, flat. Two Lake packages build them with Lean 4.35.0, except those listed under [Not built](#not-built).

- `lake build` here builds [AnomalonV000.lean](AnomalonV000.lean), [OnlineMemory.lean](OnlineMemory.lean),
  [AuditRepairs.lean](AuditRepairs.lean), [LevelClaims.lean](LevelClaims.lean) and [Recovery.lean](Recovery.lean)
  with the modules they import. No Mathlib.
- `lake exe cache get && lake build` in [mathlib](mathlib) builds the files that need Mathlib v4.35.0: 22 developments,
  [LevelClaimsMathlib.lean](LevelClaimsMathlib.lean), the six `Core*Bridge.lean` files below with the core modules they
  use, and four files of [Aleph](../../../fm/lean/Aleph/SciencesTFQMPaper) that ANM-158 rests on.

[AuditRepairs.lean](AuditRepairs.lean) holds the statements that replaced weaker, wrong or empty ones
in the [2026-12-30 audit](../docs/audit_001.md). The two `LevelClaims` files prove CODA-01 to 11 and the
induction under CODA-24, as stated in the [level notes](../levels). [Recovery.lean](Recovery.lean) holds the claims recovered
from the discussions. Their records and replay script were later removed; see
[recovered_mathematics](https://github.com/dbccpage/omega_codex/blob/a8b16d1340/atlas/000-ANOMALON/foundations/recovered_mathematics/RECOVERY_REPORT.md).

## Owners of repeated results

In each pair the theorems whose names end in `_from_core` are derived from the core file, and each bridge ends with
checks that they have the types of the originals. Two of them have no original and so no such check:
`everyInitialReachesEveryTarget_iff_cuts_from_core` and `exists_hittingOpt_iff_from_core`. The other theorems of the Mathlib file rest on their own proofs.
Each bridge says at its top which those are.

| Core file, the owner | Mathlib file with the same results | Bridge | Terms |
|---|---|---|---|
| Acquisition | MonotoneAcquisition | [CoreFinsetBridge](CoreFinsetBridge.lean) | Finite types |
| Acquisition | OptimalCounterexampleAcquisition | [CoreCegarBridge](CoreCegarBridge.lean) | Finite types |
| ObstructionRealization | ObstructionHypergraphRealization | [CoreRealizationBridge](CoreRealizationBridge.lean) | Finite types |
| GeneralGlobalization | AcyclicGlobalization | [CoreGlobalizationBridge](CoreGlobalizationBridge.lean) | Types in the lowest universe |
| GeneralRepairAndGames | ProtectedRepairCuts | [CoreRepairCutsBridge](CoreRepairCutsBridge.lean) | Types in the lowest universe |
| GeneralRepairAndGames | AdversarialRepair | [CoreGamesBridge](CoreGamesBridge.lean) | Types in the lowest universe |

## Not built

Six files are fragments. The definitions they use are in no revision of this repository, so they
cannot be compiled and nothing in the paper rests on them: HiddenFirstHitRepair.lean,
MinimumPhantomFreeLibraries.lean, OptimalAdaptiveAcquisition.lean,
OptimalEnergyInterfaceAcquisition.lean, QuantitativeGlobalization.lean and
RelationalTransferCalculus.lean.

Seven files were added on 2026-12-31 and belong to no build target: AlternationDepthOfGoals.lean, AnytimeFalseDiscoveryControl.lean,
ConsistencyOrderOfAHypergraph.lean, InvariantLanguageCompleteness.lean, LearningLawsFromRefutations.lean, MissingEquation.lean and
TwoSidedRepairCertificates.lean. Six of them do not compile as they stand; for AlternationDepthOfGoals.lean this was not settled.
LearningLawsFromRefutations.lean holds only `#print axioms` lines. No claim here cites them.
[PR 1932](https://github.com/dbccpage/omega_codex/pull/1932) repairs and records six of them.

Three files are scripts, run with `lake env lean` after a build: AxiomAudit.lean prints axioms,
CheckClaims.lean and CheckDuplicates.lean check the recovered claims.
