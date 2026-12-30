import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.TameInertiaReduction
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.InertiaClosed
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.CentraliserStatements

noncomputable section

namespace PadicSections
namespace G

theorem tameInertiaProperty_of_inertiaCentralizingConjugate (h : InertiaCentralizingConjugate) : TameInertiaProperty := by
  intro p _ F K' _ _ _ _ _ hK r r' s ta ta' hr hr' hrp hrp' hta hits hsyl hta' hits'
  obtain ⟨g, hg, hc⟩ := h p F K' hK r r' s ta ta' hr hr' hrp hrp' hta hits hsyl hits' hta'
  refine ⟨g⁻¹, (InertiaGroupClosed.sub s).inv_mem (show g ∈ InertiaGroupClosed.sub s from hg), ?_⟩
  rw [inv_inv, hc.eq, mul_inv_cancel_right]
  exact subset_closure (Subgroup.mem_zpowers ta)

theorem ratFuncProRFixesAtMostOnePlace_of_galoisInertia (hF : RatFuncZModIsFunctionField) (hN : FunctionFieldGaloisInertia) : RatFuncProRFixesAtMostOnePlace := by
  intro p _ r hr hrp
  exact (hN p (ZMod p) (RatFunc (ZMod p))).n2 r hr
    (isFiniteFunctionFieldSetting_closure p (ZMod p) Fact.out inferInstance inferInstance (hF p)) hrp

theorem inertialPairUniqueUpToInertia_of_l1d (hC : InertiaCentralizingConjugate) (hF : RatFuncZModIsFunctionField) (hN : FunctionFieldGaloisInertia) :
    InertialPairUniqueUpToInertia :=
  inertialPairUniqueUpToInertia_of_tameInertia (ratFuncProRFixesAtMostOnePlace_of_galoisInertia hF hN) inertiaGroupClosed_holds (tameInertiaProperty_of_inertiaCentralizingConjugate hC)

end G
end PadicSections
