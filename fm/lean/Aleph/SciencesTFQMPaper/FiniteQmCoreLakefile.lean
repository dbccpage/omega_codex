import Lake
open Lake DSL

package FiniteQM where
  version := v!"0.1.0"

@[default_target]
lean_lib FiniteQM where
  srcDir := "."
  roots := #[`FiniteQM]
