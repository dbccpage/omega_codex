import Gln.AnabelianGeometry.Foundations.Curves.GenericPoints.TranscendentalValue

noncomputable section
open scoped Classical
open scoped IntermediateField.algebraAdjoinAdjoin

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

section
variable {κ₀ Ω : Type} [Field κ₀] [Field Ω] [Algebra κ₀ Ω]

def algClosureOfInitValues {i : ℕ} (t : Fin (i + 1) → Ω) : IntermediateField κ₀ Ω :=
  (algebraicClosure (IntermediateField.adjoin κ₀ (t '' {Fin.last i}ᶜ)) Ω).restrictScalars κ₀

theorem isAlgClosed_algClosureOfInitValues [IsAlgClosed Ω] {i : ℕ} (t : Fin (i + 1) → Ω) :
    IsAlgClosed (algClosureOfInitValues (κ₀ := κ₀) t) :=
  (algebraicClosure.isAlgClosure (F := IntermediateField.adjoin κ₀ (t '' {Fin.last i}ᶜ)) (E := Ω)).isAlgClosed

theorem mem_algClosureOfInitValues_of_isAlgebraic {i : ℕ} (t : Fin (i + 1) → Ω) (j : Fin i) (z : Ω)
    (hz : IsAlgebraic (Algebra.adjoin κ₀ {t (Fin.castSucc j)}) z) : z ∈ algClosureOfInitValues (κ₀ := κ₀) t := by
  show z ∈ algebraicClosure (IntermediateField.adjoin κ₀ (t '' {Fin.last i}ᶜ)) Ω
  rw [mem_algebraicClosure_iff]
  apply IntermediateField.isAlgebraic_adjoin_iff.mpr
  refine hz.tower_top_of_subalgebra_le (Algebra.adjoin_mono ?_)
  rw [Set.singleton_subset_iff]
  exact ⟨Fin.castSucc j, (Fin.castSucc_lt_last j).ne, rfl⟩

theorem last_not_mem_algClosureOfInitValues {i : ℕ} (t : Fin (i + 1) → Ω) (ht : AlgebraicIndependent κ₀ t) :
    t (Fin.last i) ∉ algClosureOfInitValues (κ₀ := κ₀) t := by
  intro h
  have hsplit := (AlgebraicIndependent.iff_transcendental_adjoin_image (Fin.last i)).mp ht
  have h1 : t (Fin.last i) ∈ algebraicClosure (IntermediateField.adjoin κ₀ (t '' {Fin.last i}ᶜ)) Ω := h
  rw [mem_algebraicClosure_iff] at h1
  exact hsplit.2 (IntermediateField.isAlgebraic_adjoin_iff.mp h1)

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
