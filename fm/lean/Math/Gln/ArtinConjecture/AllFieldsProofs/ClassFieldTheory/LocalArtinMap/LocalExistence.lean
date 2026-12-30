import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.LocalArtinMap.UniquenessStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction

set_option autoImplicit false

noncomputable section

open scoped NumberField
open IsDedekindDomain NumberField DworkFamily.St AutomorphyLiftingStatement WeilDeligneTheory

namespace ArtinAllFieldsLemmas.LocalNormGroupExistence

theorem modelExtensionCompat_holds : LocalCorrespondence.ModelExtensionCompat := WeilDeligneDictionary.ovFact LocalCorrespondence.resInj

theorem localExistenceAt_of_model {x : LocalCorrespondence.LF} (M : LocalCorrespondence.LocalFieldModel x) : ArtinAllFieldsProofs.SatoTateObjects.LocExAt x := by
  intro U hU hi
  let f : M.pt.Kˣ →* x.Kˣ := Units.map M.c.toRingHom.toMonoidHom
  have hf : Function.Surjective f := fun a =>
    ⟨Units.map M.c.symm.toRingHom.toMonoidHom a, Units.ext (M.c.apply_symm_apply (a : x.K))⟩
  have hc : Continuous f := Continuous.units_map _ M.tp.cont
  have hi' : (U.comap f).FiniteIndex :=
    ⟨by rw [Subgroup.index_comap_of_surjective U hf]; exact hi.index_ne_zero⟩
  obtain ⟨y, hy, he⟩ := (ClassFieldsTheory.classFieldTheory_of_reciprocity.le M.pt (U.comap f)).2 ⟨hU.preimage hc, hi'⟩
  obtain ⟨L, -, hL, -, hn, hab⟩ := (LocalCorrespondence.Fin0.arc modelExtensionCompat_holds x M).1 y hy.1
  refine ⟨L, hL, hab.2 hy, fun a => ?_⟩
  obtain ⟨a', rfl⟩ := hf a
  show f a' ∈ U ↔ ∃ b : L, M.c (a' : M.pt.K) = Algebra.norm x.K b
  rw [hn a', ← he]
  exact Iff.rfl

theorem main : ArtinAllFieldsProofs.SatoTateObjects.LocalExistenceTheorem := by
  unfold ArtinAllFieldsProofs.SatoTateObjects.LocalExistenceTheorem
  intro K _ v
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds (LocalCorrespondence.lf v)
  exact localExistenceAt_of_model M

end ArtinAllFieldsLemmas.LocalNormGroupExistence

theorem ArtinAllFieldsProofs.SatoTateObjects.localExistenceTheorem_holds : ArtinAllFieldsProofs.SatoTateObjects.LocalExistenceTheorem := ArtinAllFieldsLemmas.LocalNormGroupExistence.main
