import Lake
open Lake DSL

package «primitive_axiomatics» where
  version := v!"2.10.0"
  buildDir := "b"

@[default_target]
lean_lib «PrimitiveAxiomatics» where
  srcDir := "."
  roots := #[
    `Core,
    `TriangleReplay,
    `KappaWellDefined,
    `ExactSequence,
    `ClosureRatioBound,
    `ObserverPassivity,
    `ObserverFamilyPoset,
    `GrammarBound,
    `ConstructorIncrement
  ]
