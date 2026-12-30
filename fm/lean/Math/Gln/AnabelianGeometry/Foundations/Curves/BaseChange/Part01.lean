import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.LinearDisjointness

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem curveBaseChange_third_part_holds : BaseChangeGenusInvariant := by
  intro k L κ F _ _ _ _ _ _ _ _ _ _ hF g hg
  letI := compositeConstantAlgebra (k := k) (κ := κ) (F := F)
  haveI := isScalarTower_constants_compositeConstantAlgebra (k := k) (κ := κ) (F := F)
  haveI := isScalarTower_functionField_compositeConstantAlgebra hF
  exact ((finrank_and_genus_eq_of_constant_extension (k1 := k) (KK := κ) (F1 := L) (F := F) (isModel_of_isConstantCompositum hF)
    (fun x => (UltralimitFunctionField.constantExtension_one_holds k κ L F (isModel_of_isConstantCompositum hF)).1 x |>.exists.choose)
    (fun x => ((UltralimitFunctionField.constantExtension_one_holds k κ L F (isModel_of_isConstantCompositum hF)).1 x).exists.choose_spec)).2 g).1 hg

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
