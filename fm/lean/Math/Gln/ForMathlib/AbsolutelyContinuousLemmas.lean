module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

public section

open Lean Elab Command in
local elab "if_missing " name:ident " => " command:command : command => do
  unless (← getEnv).contains name.getId do elabCommand command

open Set Filter NNReal

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} {K : ℝ≥0} {t : Set X}
  {g : ℝ → X} {a b : ℝ}

private theorem comp_absCont (hf : LipschitzOnWith K f t) (hg : MapsTo g (uIcc a b) t)
    (h : AbsolutelyContinuousOnInterval g a b) : AbsolutelyContinuousOnInterval (f ∘ g) a b := by
  apply squeeze_zero' ?_ ?_ (by simpa using Tendsto.const_mul (K : ℝ) h)
  · exact .of_forall fun _ ↦ by positivity
  rw [eventually_inf_principal]
  filter_upwards with (n, I) hnI
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦
    hf.dist_le_mul _ (hg (hnI.left i hi).left) _ (hg (hnI.left i hi).right)

if_missing LipschitzOnWith.comp_absolutelyContinuousOnInterval =>
  theorem LipschitzOnWith.comp_absolutelyContinuousOnInterval (hf : LipschitzOnWith K f t)
      {g : ℝ → X} {a b : ℝ} (hg : MapsTo g (uIcc a b) t)
      (h : AbsolutelyContinuousOnInterval g a b) : AbsolutelyContinuousOnInterval (f ∘ g) a b :=
    comp_absCont hf hg h
if_missing LipschitzWith.comp_absolutelyContinuousOnInterval =>
  theorem LipschitzWith.comp_absolutelyContinuousOnInterval (hf : LipschitzWith K f)
      {g : ℝ → X} {a b : ℝ} (h : AbsolutelyContinuousOnInterval g a b) :
      AbsolutelyContinuousOnInterval (f ∘ g) a b :=
    comp_absCont hf.lipschitzOnWith (mapsTo_univ _ _) h
