import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.GoodLayerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Part04

noncomputable section
namespace ProPGrothendieck.BigImage₂
def WeightsGiveGoodLayers : Prop := MultiplicityOne₅.ForAllContinuousActions fun p _ Y E _ _ k => MonodromyTensorLemmas.Kw p k → MulAut.conj.range ≤ k.range → ∀ (G : Type) [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] (f : G →* E), Continuous f → Function.Surjective f → HasGoodDeepLayers p (k.comp f)
end ProPGrothendieck.BigImage₂
