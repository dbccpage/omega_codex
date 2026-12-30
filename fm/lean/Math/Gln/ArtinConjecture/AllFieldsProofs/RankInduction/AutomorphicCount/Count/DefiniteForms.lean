import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem formsH_holds : FormsH := by
  intro hGD p _ C k _ _ P W
  let _ := UnitaryBaseChange.DefiniteFrameBoxes.dS k C.b
  have _ := UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra k C.b
  obtain ⟨M, i, hAF, hT⟩ := hGD k C.b (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ C.b k) (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k C.b) (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) W.l P.unr
    (le_trans (by norm_num) C.two_le) (fun _ _ => rfl)
  exact ⟨⟨M, i⟩, hAF, (hT {P.w₁} (Or.inl ⟨⟨UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeMatrixFrame P.unr P.so⟩, Finset.singleton_nonempty _⟩)).1, hT⟩

end ArtinAllFieldsProofs.EligibleFormCount.Count
