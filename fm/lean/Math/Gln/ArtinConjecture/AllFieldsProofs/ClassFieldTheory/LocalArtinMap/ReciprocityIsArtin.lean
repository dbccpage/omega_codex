import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.LocalArtinMap.UniquenessStatements

set_option autoImplicit false

noncomputable section

open scoped NumberField
open IsDedekindDomain NumberField DworkFamily.St AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F

namespace ArtinAllFieldsLemmas.ReciprocityArtinModel

theorem isArtinMapAt_model (x : LocalCorrespondence.LF) (M : LocalCorrespondence.LocalFieldModel x) :
    ArtinAllFieldsProofs.SatoTateObjects.IsArtinMapAt x ((Units.map M.c.toRingHom.toMonoidHom).comp
      ((WeilDeligneTheory.weilReciprocityMap M.pt).comp M.θ.toMonoidHom)) := by
  refine ⟨fun u => ?_, fun w => ?_, fun L _ _ w => ?_⟩
  · obtain ⟨w, e⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity M.pt (Units.map M.c.symm.toRingHom.toMonoidHom u)
    refine ⟨M.θ.symm w, Units.ext ?_⟩
    simp [e]
  · change ‖M.c (WeilDeligneTheory.weilReciprocityMap M.pt (M.θ w) : M.pt.K)‖ = _
    rw [M.tp.nrm, SymplecticTransfer.norm_of_val M.pt.v (rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity _ _), M.deg, M.tp.q]
    rfl
  · obtain ⟨z, -, fd, hfix, hnm, hab⟩ := (LocalCorrespondence.Fin0.arc WeilDeligneDictionary.Fin1.ovFact x M).2 L inferInstance
    have hz : M.pt.Ab z := hab.1 inferInstance
    rw [hfix, LocalCorrespondence.ArtinReciprocityMembership.rec_mem _ _ z hz, ← hnm]
    rfl

end ArtinAllFieldsLemmas.ReciprocityArtinModel

theorem ArtinAllFieldsProofs.SatoTateObjects.reciprocityIsArtinMap_holds : ArtinAllFieldsProofs.SatoTateObjects.ReciprocityIsArtinMap := by
  unfold ArtinAllFieldsProofs.SatoTateObjects.ReciprocityIsArtinMap
  intro K _ P hP v i hov hOver hInd
  let pt : WeilDeligneTheory.Pt := ⟨K, inferInstance, v, P, hP, hov⟩
  have hpre : LocalCorrespondence.Pre (LocalCorrespondence.lf v) pt (RingEquiv.refl _) i := ⟨⟨fun _ => rfl, rfl⟩, hOver, hInd⟩
  let M : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf v) := hpre.toModel₂ LocalCorrespondence.Fin0.dw3
  refine ⟨_, ArtinAllFieldsLemmas.ReciprocityArtinModel.isArtinMapAt_model _ M, fun w g _ hg => ?_⟩
  have e : ((M.θ w : M.pt.W) : AbsGaloisRat) = g := by
    apply AlgEquiv.ext
    intro z
    exact i.injective ((M.eq w z).trans (hg z).symm)
  subst e
  exact ⟨(M.θ w).2, Units.ext rfl⟩
