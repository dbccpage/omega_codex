import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.Places

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem existsUnique_place_comap_eq {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
    [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F] (hF : IsConstantCompositum k L κ F) (y : B.HPlace k L) :
    ∃! P : B.HPlace κ F, P.1.comap (algebraMap L F) = y.1 := by
  letI := compositeConstantAlgebra (k := k) (κ := κ) (F := F)
  haveI := isScalarTower_constants_compositeConstantAlgebra (k := k) (κ := κ) (F := F)
  haveI := isScalarTower_functionField_compositeConstantAlgebra hF
  exact (UltralimitFunctionField.constantExtension_one_holds k κ L F (isModel_of_isConstantCompositum hF)).1 y

theorem place_eq_lift_or_contains_base_field {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
    [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F] (hF : IsConstantCompositum k L κ F)
    (up : B.HPlace k L → B.HPlace κ F) (hup : ∀ y : B.HPlace k L, (up y).1.comap (algebraMap L F) = y.1)
    (P : B.HPlace κ F) : (∃ y, P = up y) ∨ ∀ f : L, algebraMap L F f ∈ P.1 := by
  by_cases hQ : P.1.comap (algebraMap L F) = ⊤
  · right
    intro f
    have : f ∈ P.1.comap (algebraMap L F) := hQ ▸ ValuationSubring.mem_top f
    exact this
  · left
    have hk : ∀ a : k, algebraMap k L a ∈ P.1.comap (algebraMap L F) := by
      intro a
      show algebraMap L F (algebraMap k L a) ∈ P.1
      rw [hF.2.2.1]
      exact P.2.1 _
    let y : B.HPlace k L := ⟨P.1.comap (algebraMap L F), hk, hQ⟩
    refine ⟨y, ?_⟩
    obtain ⟨Q, -, hQu⟩ := existsUnique_place_comap_eq hF y
    rw [hQu P rfl, hQu (up y) (hup y)]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
