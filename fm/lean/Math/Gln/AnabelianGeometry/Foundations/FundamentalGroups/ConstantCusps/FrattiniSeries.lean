import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroReduction

noncomputable section

namespace PadicSections
namespace G
namespace HR

theorem conj_mem_frattiniSeries {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (l : ℕ) (F : Subgroup E) (hF : F.Normal) :
    ∀ (j : ℕ) (e : E), ∀ x ∈ frattiniSeries l F j, e * x * e⁻¹ ∈ frattiniSeries l F j
  | 0 => fun e x hx => hF.conj_mem x hx e
  | j + 1 => fun e => by
    have ih := conj_mem_frattiniSeries l F hF j
    let K : Subgroup E := (frattiniSeries l F (j + 1)).comap (MulAut.conj e).toMonoidHom
    have hKc : IsClosed (K : Set E) :=
      (Subgroup.isClosed_topologicalClosure _).preimage
        ((continuous_const.mul continuous_id).mul continuous_const : Continuous fun x : E => e * x * e⁻¹)
    have hle : frattiniSeries l F (j + 1) ≤ K := by
      show (Subgroup.closure ({y | ∃ x ∈ frattiniSeries l F j, y = x ^ l} ∪
        {y | ∃ x ∈ frattiniSeries l F j, ∃ z ∈ frattiniSeries l F j, y = x * z * x⁻¹ * z⁻¹})).topologicalClosure ≤ K
      refine Subgroup.topologicalClosure_minimal _ ?_ hKc
      rw [Subgroup.closure_le]
      rintro y (⟨x, hx, rfl⟩ | ⟨x, hx, z, hz, rfl⟩)
      · show e * x ^ l * e⁻¹ ∈ frattiniSeries l F (j + 1)
        refine Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inl ⟨e * x * e⁻¹, ih e x hx, ?_⟩))
        exact conj_pow.symm
      · show e * (x * z * x⁻¹ * z⁻¹) * e⁻¹ ∈ frattiniSeries l F (j + 1)
        refine Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
          (Or.inr ⟨e * x * e⁻¹, ih e x hx, e * z * e⁻¹, ih e z hz, ?_⟩))
        group
    intro x hx
    exact hle hx

theorem frattiniSeries_le {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (l : ℕ) (F : Subgroup E) (hF : IsClosed (F : Set E)) : ∀ j, frattiniSeries l F j ≤ F
  | 0 => le_rfl
  | j + 1 => by
    have ih := frattiniSeries_le l F hF j
    show (Subgroup.closure ({y | ∃ x ∈ frattiniSeries l F j, y = x ^ l} ∪
      {y | ∃ x ∈ frattiniSeries l F j, ∃ z ∈ frattiniSeries l F j, y = x * z * x⁻¹ * z⁻¹})).topologicalClosure ≤ F
    refine Subgroup.topologicalClosure_minimal _ ?_ hF
    rw [Subgroup.closure_le]
    rintro y (⟨x, hx, rfl⟩ | ⟨x, hx, z, hz, rfl⟩)
    · exact F.pow_mem (ih hx) _
    · exact F.mul_mem (F.mul_mem (F.mul_mem (ih hx) (ih hz)) (F.inv_mem (ih hx))) (F.inv_mem (ih hz))

theorem commutator_mem_frattiniSeries_one {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (l : ℕ) (F : Subgroup E) {x z : E} (hx : x ∈ F) (hz : z ∈ F) :
    x * z * x⁻¹ * z⁻¹ ∈ frattiniSeries l F 1 :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inr ⟨x, hx, z, hz, rfl⟩))

end HR
end G
end PadicSections
