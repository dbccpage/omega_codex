import Lake
open Lake DSL

package «governed_swarm» where
  version := v!"0.1.0"

@[default_target]
lean_lib «GovernedSwarm» where
  srcDir := "."
  roots := #[`GovernedSwarm]

-- Moved from PO-002 (projection_residuals_ai_governance/lean4, package «compositional_assurance»,
-- toolchain v4.32.2) at the GAP-007 merge; built here under this package's v4.34.0 toolchain.
@[default_target]
lean_lib «CompositionalAssurance» where
  srcDir := "."
  roots := #[
    `CompositionalAssurance.Basic,
    `CompositionalAssurance.EvaluatedPathKernel,
    `CompositionalAssurance.CarrierCollision,
    `CompositionalAssurance.MasterSoundness,
    `CompositionalAssurance.AgentComposition
  ]
