import Lake
open Lake DSL

package «gs002» where
  version := v!"0.1.0"
  buildDir := "b"
  packagesDir := "p"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

@[default_target]
lean_lib «GS002» where
  srcDir := "."
  roots := #[
    `Core,
    `TriangleSeparation,
    `SOkLocalGauge,
    `WeightedCycleQuotient,
    `EdgeDecomposition,
    `MixedClosureBound,
    `MixedDualityWeak,
    `CycleExactness
  ]
