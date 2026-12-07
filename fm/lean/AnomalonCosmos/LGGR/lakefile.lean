import Lake
open Lake DSL

package «LGGR» where
  version := v!"0.1.0"
  buildDir := "b"

lean_lib LggrVII where
  srcDir := "../../fm/lean/Math/LGGR"

lean_lib LggrVIII where
  srcDir := "../../fm/lean/LGGR"

@[default_target]
lean_lib «LGGR» where
  srcDir := "."
  roots := #[
    `PrimitiveDifference,
    `WorldLGGRWitness,
    `CheckAxioms
  ]
