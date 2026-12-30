import Gln.ArtinConjecture.AllFields.Assembly.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Field
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.LocalArtinMap.ArtinAsReciprocity
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.LocalArtinMap.Uniqueness
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.LocalArtinMap.LocalExistence
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.LocalArtinMap.ReciprocityIsArtin
namespace ArtinAllFields.Top
open ArtinSoluble ArtinSoluble.C.Zeta

theorem exists_isArtin : ∃ art, LocalCorrespondence.IsArt art ∧ ∀ (K : IntermediateField ℚ Qb) [NumberField K] (P : QPlace) (g : (ArtinReciprocity.pt K P).W),
    (g.1 : GQ) ∈ P.I → IsArtin art (pl K P) P g.1 (WeilDeligneTheory.weilReciprocityMap (ArtinReciprocity.pt K P) g) := by
  have any : LocalCorrespondence.ModelNonempty := LocalCorrespondence.Fin0.modelNonempty_holds
  have ex (x : LocalCorrespondence.LF) : ∃ a, ArtinAllFieldsProofs.SatoTateObjects.IsArtinMapAt x a := ⟨_, ArtinAllFieldsLemmas.ReciprocityArtinModel.isArtinMapAt_model x (any x).some⟩
  choose art h using ex
  refine ⟨art, h, fun K _ P g m => ?_⟩
  have dw : LocalCorrespondence.PremodelExistence := LocalCorrespondence.dw4
  obtain ⟨i, pre⟩ := dw.1 (LocalCorrespondence.lf (pl K P)) (ArtinReciprocity.pt K P) (RingEquiv.refl _) ⟨fun _ => rfl, rfl⟩
  let M := pre.toModel₂ LocalCorrespondence.Fin0.dw3
  obtain ⟨w, rfl⟩ := M.θ.surjective g
  have gal : ((M.θ w).1 : CharactersWithLocalConditions.G) ∈ CharactersWithLocalConditions.Gal K := ((WeilDeligneTheory.weil.le _).2 (M.θ w).2).2
  obtain ⟨_, e⟩ := ArtinAllFieldsProofs.SatoTateObjects.artinReciprocityReduction_holds ArtinAllFieldsProofs.SatoTateObjects.artinMapUnique_holds ArtinAllFieldsProofs.SatoTateObjects.localExistenceTheorem_holds ArtinAllFieldsProofs.SatoTateObjects.reciprocityIsArtinMap_holds K art h P.ideal (ArtinReciprocity.pt K P).5 (pl K P) i
    (ArtinReciprocity.pt K P).6 pre.2 pre.3 w _ gal (M.eq w)
  exact ⟨i, w, pre.2, pre.3, (M.deg w).symm.trans ((WeilDeligneTheory.weil.ker _ _ (M.θ w).2).1.2 ⟨m, gal⟩), M.eq w, e⟩
end ArtinAllFields.Top
