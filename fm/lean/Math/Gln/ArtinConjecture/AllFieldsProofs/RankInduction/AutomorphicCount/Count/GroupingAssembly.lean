import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Descent
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.MultiplicityBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GeneralLinearCount.ConstituentBound
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open NumberField
open scoped Classical
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

theorem groupH_of_nodes : GroupH := by
  intro hU p _ C k _ _ w ι P W F hP hW hF
  obtain ⟨c, hc⟩ := boundedMultiplicityOfDescent_holds down3cG_holds hU p C k P W F hP hF
  refine ⟨c, fun r Ny σ Pi hind hy y₀ => ?_⟩
  set s := Finset.univ.filter fun y => ∀ v, v ∉ W.Tower₅.S → AutomorphicTensorProduct.sat ((Pi y).loc v) = AutomorphicTensorProduct.sat ((Pi y₀).loc v) with hs
  refine hc (Pi y₀) s.card (fun i => Ny (s.equivFin.symm i).1) (fun i => σ (s.equivFin.symm i).1)
    (hind.comp (Subtype.val_injective.comp s.equivFin.symm.injective)) fun i => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hy (s.equivFin.symm i).1
  have hmem := (Finset.mem_filter.1 (s.equivFin.symm i).2).2
  have e : Pi (s.equivFin.symm i).1 = Pi y₀ :=
    ArtinGaloisProofs.CuspidalSpaceEquality.cuspEq (Nat.succ_pos _) _ _ h4.coh.1 (hy y₀).2.2.2.coh.1 W.Tower₅.S hmem
  rw [← e]
  exact ⟨h1, h2, h3, h4⟩

end ArtinAllFieldsProofs.EligibleFormCount.Count
