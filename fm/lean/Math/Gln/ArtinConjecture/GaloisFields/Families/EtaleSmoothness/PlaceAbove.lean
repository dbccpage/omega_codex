import Gln.ArtinConjecture.GaloisFields.Families.EtaleSmoothness.Smooth
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.RankOneCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.ArtinMapTransfer
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MonomialFamilies.FrobeniusEigenvalues
import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.SplitCompletely
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
noncomputable section
namespace ArtinGaloisProofs.rk_l2
open LocalCorrespondence (lf)

variable {B : ArtinGalois.Fam.Base} {D D' : ArtinGalois.Fam.Datum B}

set_option maxHeartbeats 800000 in
theorem partner (L : ArtinGalois.Fam.DatumLiesOver D D') (v : D.P) : ∃ (v' : D'.P) (e : LocalCorrespondence.Ext (lf v.1) (lf v'.1)),
    ArtinGalois.Fam.EOv L.hF e ∧ e.deg ≠ 0 ∧ ∀ x : (v.1.adicCompletionIntegers D.F)ˣ,
      ∃ x' : (v'.1.adicCompletionIntegers D'.F)ˣ,
        e.nm ((x' : v'.1.adicCompletionIntegers D'.F) : v'.1.adicCompletion D'.F) =
          ((x ^ e.deg : (v.1.adicCompletionIntegers D.F)ˣ) : v.1.adicCompletionIntegers D.F) := by
  letI : Algebra D.F D'.F := (IntermediateField.inclusion L.hF).toRingHom.toAlgebra
  obtain ⟨w, hw⟩ := ArtinGaloisProofs.e_e51.exists_over (K := D'.F) v.1
  have hOv : ArtinGalois.Fam.PlaceLiesAbove w v.1 := (ArtinGaloisProofs.PlacesOverExtension.placeOver_iff L.hF w v.1).2 (by rw [← hw]; rfl)
  refine ⟨⟨w, (L.hP w).2 ⟨v.1, v.2, hOv⟩⟩, ?_⟩
  obtain ⟨e, he⟩ : ∃ e : LocalCorrespondence.Ext (lf v.1) (lf w), e.Over := hw ▸ ArtinGaloisProofs.l3b.llc.2.1.2.2 D.F D'.F w
  refine ⟨e, he, ArtinGaloisProofs.MonomialFamilySmallness.over_deg_ne w hw e he, fun x => ?_⟩
  let u : v.1.Extension (𝓞 D'.F) := ⟨w, hw⟩
  have hf : (e.f : v.1.adicCompletion D.F → w.adicCompletion D'.F) =
      Extension.adicCompletionSemialgHom D.F D'.F u :=
    ArtinGaloisProofs.e_deg.eq_on e.cont (Extension.adicCompletionSemialgHom_continuous D.F D'.F u) fun a => by
      rw [he a]; exact ((Extension.adicCompletionSemialgHom D.F D'.F u).commutes a).symm
  have hint : ∀ y : v.1.adicCompletionIntegers D.F, e.f y ∈ w.adicCompletionIntegers D'.F := fun y => by
    rw [hf]; exact Extension.adicCompletionSemialgHom_image_adicCompletionIntegers D.F D'.F u ⟨y, y.2, rfl⟩
  have hmul : e.f ((x : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) *
      e.f (((x⁻¹ : (v.1.adicCompletionIntegers D.F)ˣ) : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) = 1 := by
    rw [← map_mul, ← map_one e.f]
    congr 1
    exact_mod_cast congrArg (fun y : v.1.adicCompletionIntegers D.F => (y : v.1.adicCompletion D.F))
      (Units.mul_inv x)
  let x' : (w.adicCompletionIntegers D'.F)ˣ :=
    Units.mkOfMulEqOne ⟨e.f _, hint x⟩ ⟨e.f _, hint ((x⁻¹ : (v.1.adicCompletionIntegers D.F)ˣ) : _)⟩
      (Subtype.ext hmul)
  refine ⟨x', ?_⟩
  show e.nm (e.f ((x : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F)) = _
  rw [ArtinGaloisProofs.l3b.norm_embedding_eq_pow_deg]
  push_cast
  rfl

end ArtinGaloisProofs.rk_l2
