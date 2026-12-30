import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Operations
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.GammaSpaceWeakPushout
open ArtinAllFields ArtinAllFields.GammaSpaceModel CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory

theorem stableHomologyEquivalences_hasTwoOutOfThreeProperty (p : ℕ) (I : Type) [SmallCategory I] :
    (stableHomologyEquivalences p I).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg i := by
    have : QuasiIso ((ch (ZMod p)).map (f.app i)) := hf i
    have : QuasiIso ((ch (ZMod p)).map (g.app i)) := hg i
    change QuasiIso ((ch (ZMod p)).map ((f ≫ g).app i))
    rw [NatTrans.comp_app, Functor.map_comp]
    infer_instance
  of_postcomp f g hg hfg i := by
    have : QuasiIso ((ch (ZMod p)).map (g.app i)) := hg i
    have h : QuasiIso ((ch (ZMod p)).map ((f ≫ g).app i)) := hfg i
    rw [NatTrans.comp_app, Functor.map_comp] at h
    exact quasiIso_of_comp_right _ ((ch (ZMod p)).map (g.app i))
  of_precomp f g hf hfg i := by
    have : QuasiIso ((ch (ZMod p)).map (f.app i)) := hf i
    have h : QuasiIso ((ch (ZMod p)).map ((f ≫ g).app i)) := hfg i
    rw [NatTrans.comp_app, Functor.map_comp] at h
    exact quasiIso_of_comp_left ((ch (ZMod p)).map (f.app i)) _

theorem stableHomologyEquivalences_containsIdentities (p : ℕ) (I : Type) [SmallCategory I] : (stableHomologyEquivalences p I).ContainsIdentities where
  id_mem X i := by
    change QuasiIso ((ch (ZMod p)).map ((𝟙 X : X ⟶ X).app i))
    rw [NatTrans.id_app, CategoryTheory.Functor.map_id]
    infer_instance

end ArtinAllFieldsProofs.GammaSpaceWeakPushout
