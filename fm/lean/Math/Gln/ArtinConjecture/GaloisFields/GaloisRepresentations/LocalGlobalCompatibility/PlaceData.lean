import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.AbovePStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.InductionConclusion
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupEmbeddings.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupEmbeddings.InducedPlace
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupEmbeddings.Density
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.HeckeCharacter
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupEmbeddings.GaloisImage
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LayerMultiplicities.PlaceOfEmbedding
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.RankOneCharacter
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.TotallyComplexComposite
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.PlacesByCosets
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open LocalCorrespondence (lf)
open ArtinGalois.Fam

theorem place_data {B : Base} {D : Datum B} (A : F0 D) [NumberField ↥(D.K ⊔ A.M)]
    (v : RamanujanSelberg.Pl D.K) (hv : (B.p : 𝓞 D.K) ∈ v.asIdeal) (i : Qb →+* (lf v).Kb) (hi : RegularReciprocity.St.Over v i) :
    letI : Algebra D.K ↥(D.K ⊔ A.M) :=
      (IntermediateField.inclusion (le_sup_left : D.K ≤ D.K ⊔ A.M)).toRingHom.toAlgebra
    ∀ w : {w : RamanujanSelberg.Pl ↥(D.K ⊔ A.M) // w.under (𝓞 D.K) = v},
    ∃ (e : LocalCorrespondence.Ext (lf v) (lf w.1)) (s : AbsGaloisRat), e.Over ∧ e.deg = 1 ∧ (lf w.1).q = (lf v).q ∧ s ∈ Gal D.K ∧
      RegularReciprocity.St.Over w.1 (e.b.toRingHom.comp (i.comp (s : Qb →+* Qb))) := by
  intro w
  have hKt : D.K ⊔ A.M ≤ A.TildeCompositumField := sup_le_sup_left (ArtinGaloisProofs.InertiaFiniteIndex.field_le_extendedField A) _
  have hp := ArtinGaloisProofs.InductionAtP.p_mem (le_sup_left : D.K ≤ D.K ⊔ A.M) B.p v w.1 w.2 hv
  obtain ⟨e, he, hd, hq⟩ :=
    ArtinGaloisProofs.InductionAtP.ext_dat ArtinGaloisProofs.l3b.llc ArtinGaloisProofs.InductionAtP.splDeg A le_sup_left D.hFK hKt v w.1 hp w.2
  have hfd := (ArtinGalois.Fam.HeckeWeakInduction.compositumDegreeEqP_holds B D A).1
  obtain ⟨s, hs, hov⟩ := (ArtinGalois.Fam.EmbeddingPlaces.n_join_holds ArtinGalois.Fam.EmbeddingPlaces.embPlace_holds
    ArtinGalois.Fam.EmbeddingPlaces.wDense_holds D.K (D.K ⊔ A.M) le_sup_left hfd v i hi).1 w.1 w.2 e he
  exact ⟨e, s, he, hd, hq, hs, hov⟩

theorem place_eq {E : Fld} [NumberField E] {x : LocalCorrespondence.LF} {w w' : RamanujanSelberg.Pl E} (e : LocalCorrespondence.Ext x (lf w))
    (e' : LocalCorrespondence.Ext x (lf w')) (i i' : Qb →+* x.Kb) (h : RegularReciprocity.St.Over w (e.b.toRingHom.comp i))
    (h' : RegularReciprocity.St.Over w' (e'.b.toRingHom.comp i')) (hii : ∀ a : E, i (a : Qb) = i' (a : Qb)) : w = w' := by
  apply HeightOneSpectrum.ext
  apply Ideal.ext
  intro a
  rw [ArtinGaloisProofs.layerMultJ.mem_iff e i h a, ArtinGaloisProofs.layerMultJ.mem_iff e' i' h' a, hii]

theorem apply_eq {L : Fld} {g g' : AbsGaloisRat} (h : g⁻¹ * g' ∈ Gal L) (x : L) : g' (x : Qb) = g (x : Qb) := by
  have hx := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h (x : Qb) x.2
  have := congrArg g hx
  rwa [AlgEquiv.mul_apply, ← AlgEquiv.mul_apply g, mul_inv_cancel, AlgEquiv.one_apply] at this

end ArtinGaloisProofs.PlacesByCosets
