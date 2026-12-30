import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.FractionField
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.FunctionField03

namespace PadicSections.G.LocalCurveModels

theorem X0g_holds : X0g := by
  intro κ F K _ _ _ _ _ hκ hK hF
  obtain ⟨L, _, _, _, hE, hc⟩ := PadicSections.G.LtL_X0_Ex.exists_ext κ F K
  exact ⟨L, inferInstance, inferInstance, inferInstance,
    PadicSections.G.ConstantExtensionFunctionField₂.isFunField_of_ext hF hE hc, hE, hc⟩

theorem X0_holds : X0 := by
  intro l κ F K _ _ _ _ _ hl hch hκ hb hK hF
  obtain ⟨L, _, _, _, hL, hE, hc⟩ := X0g_holds κ F K hκ hK hF
  exact ⟨L, inferInstance, inferInstance, inferInstance, hl, hch, hκ, hb, hK, hF, hL, hE, hc⟩

end PadicSections.G.LocalCurveModels
