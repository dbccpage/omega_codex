module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Gln.ForMathlib.CircleGroupPreliminaries

@[expose] public section

open Lean Elab Command in
local elab "if_missing " name:ident " => " command:command : command => do
  unless (← getEnv).contains name.getId do elabCommand command

if_missing Circle.instMeasurableSpace =>
  instance Circle.instMeasurableSpace : MeasurableSpace Circle :=
    inferInstanceAs (MeasurableSpace (Subtype (· ∈ Metric.sphere (0 : ℂ) 1)))
if_missing Circle.instBorelSpace =>
  instance Circle.instBorelSpace : BorelSpace Circle :=
    inferInstanceAs (BorelSpace (Subtype (· ∈ Metric.sphere (0 : ℂ) 1)))
