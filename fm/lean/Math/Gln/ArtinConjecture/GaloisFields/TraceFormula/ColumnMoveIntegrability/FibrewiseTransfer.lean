import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.L1Space.Integrable
set_option autoImplicit false
open MeasureTheory Function
noncomputable section
namespace ArtinGaloisProofs.ColumnMoveIntegrability

theorem skew_mp {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] (μ : Measure α) (ν : Measure γ)
    [SFinite μ] [SFinite ν] (T : γ → α → α) (hT : Measurable (uncurry T))
    (hmp : ∀ c, MeasurePreserving (T c) μ μ) :
    MeasurePreserving (fun x : α × γ => (T x.2 x.1, x.2)) (μ.prod ν) (μ.prod ν) := by
  have h1 : MeasurePreserving (fun p : γ × α => (id p.1, T p.1 p.2)) (ν.prod μ) (ν.prod μ) :=
    MeasurePreserving.skew_product (MeasurePreserving.id ν) hT
      (Filter.Eventually.of_forall fun c => (hmp c).map_eq)
  have h2 := (Measure.measurePreserving_swap (μ := ν) (ν := μ)).comp (h1.comp (Measure.measurePreserving_swap (μ := μ) (ν := ν)))
  exact h2

theorem transfer {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] (μ : Measure α) (ν : Measure γ)
    [SFinite μ] [SFinite ν] (T : γ → α → α) (hT : Measurable (uncurry T))
    (hmp : ∀ c, MeasurePreserving (T c) μ μ) (H G : α × γ → ℂ)
    (hG : ∀ x, G x = H (T x.2 x.1, x.2)) (hH : Integrable H (μ.prod ν)) : Integrable G (μ.prod ν) := by
  have e : G = H ∘ (fun x : α × γ => (T x.2 x.1, x.2)) := funext hG
  rw [e]
  exact ((skew_mp μ ν T hT hmp).integrable_comp hH.aestronglyMeasurable).2 hH

end ArtinGaloisProofs.ColumnMoveIntegrability
