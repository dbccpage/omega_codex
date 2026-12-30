import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.UnitaryStatements
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.CoefficientSystem.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem padicCoefficientSystemExists_of (hW : ArtinGalois.UnitaryFormCount.WeylLat) : PadicCoefficientSystemExists := by
  classical
  intro k _ _ n unr so p _ ι κ l W₀ _ hκ ha hsplit hW₀
  let := UnitaryBaseChange.DefiniteFrameBoxes.dS k n
  choose X hX using fun j => hW p (2 * n + 1) (l.d j) ι (l.a ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j)) (l.ξ j) (l.hw j)
  exact ⟨_, _, _, _, _, ArtinAllFieldsProofs.CoefficientFactorBound.explicitCoefficientSystem_spec unr so ι κ l W₀ hκ ha hsplit hW₀ X hX⟩

end ArtinAllFieldsProofs.EligibleFormCount.Count
