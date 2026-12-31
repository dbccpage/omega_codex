import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.ExtensionExistence.ClosedNormalKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.ExtensionExistence₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveGroupIsomorphisms.GermsToIsomorphisms
variable (p : ℕ) [Fact p.Prime]

theorem ex_A : ExK p (kA p) := ex_of (CurveGroupType.curveModels_holds p) kernelRuleIsFunctorial_profinite_and_proP.1 fun _ _ _ S =>
  ⟨CurveFundamentalGroupGenerators.GeneratorsAssembly.as_I S, CurveFundamentalGroupGenerators.GeneratorsAssembly.as_I_closed S, fun _ => Iff.rfl, fun _ h => h⟩

theorem ex_P : ExK p (maxProPUnramifiedOutsideKernel p) := ex_of (CurveGroupType.curveModels_holds p) kernelRuleIsFunctorial_profinite_and_proP.2 fun _ _ _ S =>
  ⟨CurveSurfaceGroup.maxProPUnramifiedFixingSubgroup p S, CurveSurfaceGroup.isClosed_maxProPUnramifiedFixingSubgroup p S,
    fun _ => ⟨fun h N a b c d => h N a b c fun V O δ hV hδ => d V O hV hδ.1 δ hδ.2,
      fun h N a b c d => h N a b c fun V O hV hO δ hδ => d V O δ hV ⟨hO, hδ⟩⟩,
    fun _ h N a b _ d => h N a b d⟩

end AbsoluteGrothendieck.CurveGroupIsomorphisms.ExtensionExistence₂
