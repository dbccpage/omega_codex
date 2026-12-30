import Gln.ArtinConjecture.GaloisFields.NumberFields.Globalization.LocalFieldRealization
import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.CompositumPlace
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.DegreeOnePlaces
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.globN
open LocalCorrespondence LocalCorrespondence.LF
open DworkFamily.St (Fld Zb Gal DecompositionGroupAt)

theorem at_A (hL : LocalCorrespondence.LLC) {k K : Fld} [NumberField k] [NumberField K] (hkK : k ≤ K) (w : RamanujanSelberg.Pl k)
    (u : RamanujanSelberg.Pl K) (e : Ext (lf w) (lf u)) (hov : letI := ArtinGalois.alg hkK; e.Over)
    (huniq : letI := ArtinGalois.alg hkK; ∀ u' : RamanujanSelberg.Pl K, u'.under (𝓞 k) = w → u' = u)
    (A : Fld) [NumberField A] (hA : k ≤ A) (v1 : RamanujanSelberg.Pl A) (hv1 : letI := ArtinGalois.alg hA; v1.under (𝓞 k) = w)
    (hD : ∀ Q : Ideal Zb, Q.IsMaximal → Q.under (𝓞 A) = v1.asIdeal → DecompositionGroupAt Q ⊓ Gal A ≤ Gal K) :
    ∃ j0 : Ext (lf w) (lf v1), (letI := ArtinGalois.alg hA; j0.Over) ∧
      ∀ c : (lf u).K, ∃ c' : (lf v1).K, j0.b.symm (algebraMap _ _ c') = e.b.symm (algebraMap _ _ c) := by
  obtain ⟨A', hA'⟩ : ∃ A' : Fld, A' = A ⊔ K := ⟨_, rfl⟩
  have hAA' : A ≤ A' := hA' ▸ le_sup_left
  have hKA' : K ≤ A' := hA' ▸ le_sup_right
  haveI : FiniteDimensional ℚ A' := hA' ▸ IntermediateField.finiteDimensional_sup A K
  haveI : NumberField A' := @NumberField.mk _ _ inferInstance inferInstance
  obtain ⟨Q, hQ, hQA⟩ := ArtinGaloisProofs.F13_zero.lies_ex v1
  haveI := hQ
  obtain ⟨v1', hQA'⟩ := ArtinGaloisProofs.F13_zero.exists_place_under_of_le hAA' v1 Q hQ hQA
  have hOvw : ArtinGalois.Fam.PlaceLiesAbove v1 w := (ArtinGaloisProofs.PlacesOverExtension.placeOver_iff hA v1 w).2 (by rw [← hv1]; rfl)
  have hQk := ArtinGaloisProofs.F13_zero.under_eq_of_over hA hOvw Q hQ hQA
  obtain ⟨u', hQK⟩ := ArtinGaloisProofs.F13_zero.exists_place_under_of_le hkK w Q hQ hQk
  have hu' : u' = u := huniq u' (IsDedekindDomain.HeightOneSpectrum.ext
    ((ArtinGaloisProofs.PlacesOverExtension.placeOver_iff hkK u' w).1 ⟨Q, hQ, hQK, hQk⟩))
  subst hu'
  have hv1'u : letI := ArtinGalois.alg hKA'; v1'.under (𝓞 K) = u' := IsDedekindDomain.HeightOneSpectrum.ext
    ((ArtinGaloisProofs.PlacesOverExtension.placeOver_iff hKA' v1' u').1 ⟨Q, hQ, hQA', hQK⟩)
  have hex : ∀ u0 : RamanujanSelberg.Pl K, (letI := ArtinGalois.alg hKA'; v1'.under (𝓞 K) = u0) →
      ∃ e' : Ext (lf u0) (lf v1'), (letI := ArtinGalois.alg hKA'; e'.Over) := by
    letI := ArtinGalois.alg hKA'
    rintro _ rfl
    exact hL.2.1.2.2 K A' v1'
  obtain ⟨e', he'⟩ := hex u' hv1'u
  have hDA' : DecompositionGroupAt Q ⊓ Gal A ≤ Gal A' := fun g hg => hA' ▸ ArtinGaloisProofs.PlacesOverExtension.gal_sup hg.2 (hD Q hQ hQA hg)
  obtain ⟨-, ⟨d, hd⟩, -⟩ := ArtinGaloisProofs.F13_zero.deg_one hAA' Q hQA' hQA hDA'
  have hdeg := (ArtinGaloisProofs.F8f_blk.deg1 hAA' Q hQA' hQA hDA' d hd).1
  have hs := ArtinGaloisProofs.DescentAtP.ext_surj d hdeg
  obtain ⟨dinv, hdinv⟩ := ext_inv d hs
  let j0 : Ext (lf w) (lf v1) := comp (comp e e') dinv
  have hj0 : ∀ t, j0.b t = d.b.symm (e'.b (e.b t)) := fun t => hdinv _
  refine ⟨j0, ?_, fun c => ?_⟩
  · letI := ArtinGalois.alg hA
    letI := ArtinGalois.alg hkK
    letI := ArtinGalois.alg hKA'
    letI := ArtinGalois.alg hAA'
    intro a
    apply (algebraMap (lf v1).K (lf v1).Kb).injective
    rw [← j0.comm, hj0]
    have h1 : e.b (algebraMap _ (lf w).Kb (algebraMap k (lf w).K a)) =
        algebraMap _ _ (algebraMap K (lf u').K (algebraMap k K a)) := by rw [e.comm, hov a]
    have h2 : e'.b (algebraMap _ (lf u').Kb (algebraMap K (lf u').K (algebraMap k K a))) =
        algebraMap _ _ (algebraMap A' (lf v1').K (algebraMap K A' (algebraMap k K a))) := by
      rw [e'.comm, he']
    have h3 : d.b (algebraMap _ (lf v1).Kb (algebraMap A (lf v1).K (algebraMap k A a))) =
        algebraMap _ _ (algebraMap A' (lf v1').K (algebraMap A A' (algebraMap k A a))) := by
      rw [d.comm, hd]
    have h4 : algebraMap K A' (algebraMap k K a) = algebraMap A A' (algebraMap k A a) := Subtype.ext rfl
    rw [h1, h2, h4, ← h3, RingEquiv.symm_apply_apply]
  · obtain ⟨c', hc'⟩ := hs (e'.f c)
    refine ⟨c', ?_⟩
    rw [RingEquiv.symm_apply_eq, hj0, RingEquiv.apply_symm_apply, e'.comm, ← hc', ← d.comm,
      RingEquiv.symm_apply_apply]

end ArtinGaloisProofs.globN
