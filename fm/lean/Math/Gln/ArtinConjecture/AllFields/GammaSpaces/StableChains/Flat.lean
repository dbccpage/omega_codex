import Gln.ArtinConjecture.AllFields.GammaSpaces.Simplicial.DiagonalLemma
import Gln.ArtinConjecture.AllFields.GammaSpaces.GammaTor.CorepresentableBar
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Cross

variable (R : Type) [CommRing R] [PreservesColimitsOfSize.{0, 0} (stableSimplicialChains R)] [PreservesColimitsOfSize.{0, 0} (lin R)]

theorem quasiIso_bar {X : GammaSet₂} (h : GammaSet₂.Flat X) : QuasiIso ((underivedChains R ⋙ alternatingFaceMapComplex _).map (barAug.app X)) := by
  refine ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap _ i).2 ?_⟩
  let E := alternatingFaceMapComplex (ModuleCat.{0} R) ⋙ HomologicalComplex.homologyFunctor _ _ i
  have hE (J : Type) [SmallCategory J] [HasExactColimitsOfShape J (ModuleCat.{0} R)] : PreservesColimitsOfShape J E := by
    have : PreservesColimitsOfShape J (alternatingFaceMapComplex (ModuleCat.{0} R)) :=
      HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n =>
        (inferInstance : PreservesColimitsOfShape J ((evaluation _ (ModuleCat.{0} R)).obj (op ⦋n⦌)))
    exact comp_preservesColimitsOfShape _ _
  have : PreservesFilteredColimitsOfSize.{0, 0} E := ⟨fun J _ _ => hE J⟩
  refine h.isIso_app (Functor.whiskerLeft disc (Functor.whiskerRight (resolvedToUnderivedChains R) E)) fun n => ?_
  exact (quasiIsoAt_iff_isIso_homologyMap _ i).1 ((quasiIso_corep n R).1 i)

theorem quasiIso_resolvedToUnderivedChains {X : GSp} (h : GSp.Flat X) : QuasiIso ((alternatingFaceMapComplex _).map ((resolvedToUnderivedChains R).app X)) := by
  let f := Functor.whiskerRight (Functor.whiskerLeft X barAug) (underivedChains R)
  have : QuasiIso ((alternatingFaceMapComplex _).map ((diagonal _).map f)) :=
    ConnMap.quasiIso fun c => connMap_diagonal f c fun a => .of_quasiIso (quasiIso_bar R (h _))
  let e (W : SimplicialObject GSp) : (diagonal _).obj (W ⋙ underivedChains R) ≅ (underivedChains R).obj ((diagonal _).obj W) :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by simp [diagonal])
  let u : Arrow.mk ((diagonal _).map f) ≅ Arrow.mk ((resolvedToUnderivedChains R).app X) :=
    Arrow.isoMk (e (X ⋙ bar)) (e (X ⋙ disc)) (NatTrans.ext (funext fun n =>
      (Category.id_comp ((lin R).map (barEval (X.obj n) n))).trans (Category.comp_id _).symm))
  exact quasiIso_of_arrow_mk_iso ((alternatingFaceMapComplex _).map ((diagonal _).map f)) _
    ((alternatingFaceMapComplex _).mapArrow.mapIso u)

end ArtinAllFields.GammaSpaceModel.Cross
