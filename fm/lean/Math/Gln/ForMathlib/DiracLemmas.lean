module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Real

public section

open Lean Elab Command in
local elab "if_missing " name:ident " => " command:command : command => do
  unless (← getEnv).contains name.getId do elabCommand command

open MeasureTheory Measure
variable {α : Type*} [MeasurableSpace α] {s : Set α}

private theorem of_mem {a : α} (h : a ∈ s) : (dirac a).real s = 1 := by
  rw [measureReal_def, dirac_apply_of_mem h, ENNReal.toReal_one]

private theorem apply [MeasurableSingletonClass α] (a : α) (s : Set α) :
    (dirac a).real s = s.indicator 1 a := by
  rw [measureReal_def, dirac_apply]
  by_cases h : a ∈ s <;> simp [h]

if_missing MeasureTheory.Measure.dirac_real_apply_of_mem =>
  @[simp] theorem MeasureTheory.Measure.dirac_real_apply_of_mem {a : α} (h : a ∈ s) :
      (dirac a).real s = 1 :=
    of_mem h
if_missing MeasureTheory.Measure.dirac_real_apply =>
  @[simp] theorem MeasureTheory.Measure.dirac_real_apply [MeasurableSingletonClass α] (a : α)
      (s : Set α) : (dirac a).real s = s.indicator 1 a :=
    apply a s
