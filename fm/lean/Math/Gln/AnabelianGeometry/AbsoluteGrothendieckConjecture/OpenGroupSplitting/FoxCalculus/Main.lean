import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.Cocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrix

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup
variable (p : ℕ) [Fact p.Prime]

theorem foxDerivationExists_holds : FoxDerivationExists p := by
  intro H0 F _ _ _ _ _ _ ρ _ hA V W hV R m b q hB h act ab hP hKW
  have hb := hB.2.1
  have hab := hP.2.2.1
  exact ⟨foxDerivation hb ab W q, foxCocycleMatrix hb ab W q ρ act.G,
    ⟨fun v hv y hy => D_crossed hb hB hab hv hy, fun r => foxDerivation_basis hb r,
      fun k => foxCrossedHom_q_eq_single_natAdd hb hB hab k, fun k i => isLocallyConstant_foxDerivation hb hB hab hV k i,
      fun σ hσ y hy => foxDerivation_equivariant hA hb hB hab hP hKW σ hσ hy⟩,
    foxCocycleMatrix_one hb hB hab, fun σ hσ τ hτ => foxCocycleMatrix_mul hA hb hB hab hP hKW hσ hτ,
    fun k => foxCocycleMatrix_sub_one_mem_pow hA hb hB hab hV hP hKW k⟩

end AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
