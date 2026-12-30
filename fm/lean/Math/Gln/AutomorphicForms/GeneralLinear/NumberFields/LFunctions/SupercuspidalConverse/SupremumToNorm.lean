import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.SupremumToNormFamilies
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.Totality

noncomputable section
namespace GeneralLinearForms.Converse
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg Base Total

theorem s_norm (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_norm k := fun m hm S κ h1 h2 h3 => by
  have : NeZero m := ⟨by omega⟩
  refine ⟨cvL (j := fun y => (off S y)⁻¹) (h1.integrable_of_hasCompactSupport (μ := .haar) h2) (cont_off S).inv.measurable,
    fun w f hf hw => represents_convolutionL2_convolution _ _ hf hw, fun M R ν A B hM hR hA hB d s h w hw => ?_⟩
  obtain ⟨N, H⟩ := setup hM hR
  have d' (y) (hy : y ∈ ν.support) : RamanujanBound.Change.detPos y = 0 := by rw [detPos_eq, d y hy, neg_zero]
  exact Norm.norm_cvL H (Norm.IsNotAnnihilatedClass.twist H d') h1 h2 (fun y hy x => h3 y x (near_weak hy)) hA hB
    (fun α f hf ⟨ψ, a, b⟩ => h α f ψ (iff_levelRelationCondition_near.2 hf) (iff_levelRelationCondition_near.2 a) b) _ (Norm.image H d' (fun α f hf => iff_levelRelationCondition_near.1 (s α f (iff_levelRelationCondition_near.2 hf))) hw)

end GeneralLinearForms.Converse
