import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.UnitaryStatements
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TypeMultiplicity.IsotypicVectors
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TypeMultiplicity.DefiniteFrame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra in
theorem constituentDimBound_holds : ConstituentDimBound := by
  intro k _ _ n unr so l M i hn _ hM
  refine ⟨1, fun w₁ h₁ m θ N σ hw₁ hU hS => ?_⟩
  have nS : ∀ w, w ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB := fun w => Finset.notMem_empty w
  have loc := fun w hw => hU.2 w (nS w) hw
  rw [one_mul]
  exact ArtinAllFieldsProofs.ConstituentLevelDimension.isotypic_vectors_dim_of_spherical (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n) (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) nS unr hn M hM N hU.1 σ
    (fun w hw => ArtinAllFieldsProofs.ConstituentLevelDimension.good_of_irred_conjTransposeFrame_pull unr so w (nS w) (σ w) (loc w hw).1 (loc w hw).2.1) loc hS
    (fun w => (ArtinAllFieldsProofs.ConstituentLevelDimension.continuous_conjTransposeFrame_gl unr so w (nS w)).1) w₁ hw₁ m θ
    (LevelCharacterVectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ h₁ m θ N) (fun y hy => hy.1) (fun y hy => hy.2)

end ArtinAllFieldsProofs.EligibleFormCount.Count
