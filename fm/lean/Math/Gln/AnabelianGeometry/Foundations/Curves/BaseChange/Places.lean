import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.PrincipalDivisors

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots B

theorem curveBaseChange_places_holds : BaseChangePlacesAndDivisors := by
  intro k L κ F _ _ _ _ _ _ _ _ _ _ hF
  letI := compositeConstantAlgebra (k := k) (κ := κ) (F := F)
  haveI := isScalarTower_constants_compositeConstantAlgebra (k := k) (κ := κ) (F := F)
  haveI := isScalarTower_functionField_compositeConstantAlgebra hF
  have hC1 := (UltralimitFunctionField.constantExtension_one_holds k κ L F (isModel_of_isConstantCompositum hF)).1
  let up : HPlace k L → HPlace κ F := fun x => (hC1 x).exists.choose
  have hup : ∀ x, (up x).1.comap (algebraMap L F) = x.1 := fun x => (hC1 x).exists.choose_spec
  refine ⟨up, hup, fun f hf => divisor_algebraMap_eq_mapDomain hF up hup f hf, fun e => ?_⟩
  obtain ⟨θ, hθ⟩ := exists_place_with_values_algHom hF e
  refine ⟨θ, fun f => ⟨(hθ f).1, ?_⟩⟩
  have hex : ∃ a : κ, θ.1.valuation (algebraMap L F f - algebraMap κ F a) < 1 := ⟨e f, (hθ f).2⟩
  have hs := Classical.epsilon_spec hex
  apply UltralimitFunctionField.eq_of_valuation_algebraMap_sub_lt_one θ (a := algebraMap L F f)
  · rw [Valuation.map_sub_swap]; exact hs
  · rw [Valuation.map_sub_swap]; exact (hθ f).2

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
