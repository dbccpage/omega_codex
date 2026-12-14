import Lake
open Lake DSL

package «po000» where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

@[default_target]
lean_lib «PaperPO000» where
  srcDir := "."
  roots := #[
    `Core,
    `ProjectionTransfer,
    `ReplicaHierarchy,
    `AffineObstruction,
    `DoubleCommutatorRate,
    `SchattenOrthogonal,
    `Su2Curvature,
    `CptpMonotonicity,
    `MixedVectorDuality,
    `StrongVectorDuality,
    `QuantumTraceDuality,
    `AxiomAudit
  ]
