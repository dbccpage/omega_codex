import Gln.ArtinConjecture.GaloisFields.Families.TwistedEulerProduct.CharacterUniqueness
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AnchorClassicalPoint
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Gal AbsGaloisRat Ql)

theorem qUnr : ArtinGalois.Fam.TwistedEulerPolynomials₂.UnramifiedEulerPolynomial := by
  intro B K _ n w φ a hn hI hc ha ar ε r hL V hV
  have hs : ArtinGalois.Aut.Sph φ := hV.choose_spec.1.1
  obtain ⟨hu, hroots⟩ := (((hI.smo K n φ hn ⟨hc, hs⟩).1 ar ε r hL w).2.2 V a hV).1 ha
  obtain ⟨g0, hg0⟩ := ArtinGaloisProofs.F8T_tower.exists_frob hL.1 (LocalCorrespondence.lf w)
  obtain ⟨U, hU, hUu⟩ := ArtinGaloisProofs.UnramifiedParameterAlgebra.unr_toral hu hg0
  refine ⟨U, hU, fun i Φ g hi hΦ hg => ?_⟩
  have h1 : ∀ u g', RegularReciprocity.St.IsWeilGroupImage i u g' → ArtinGalois.Fam.galoisCharacterValue (1 : Gal K →* ℂˣ) g' = 1 := fun u g' h => by
    rw [chv_one_eq_ite, if_pos (ArtinGaloisProofs.ArtinFamilyOperations.img_gal hi h)]
  rw [Finset.filter_true_of_mem fun j _ u g' hd hg' => by
    rw [h1 u g' hg', mul_one, ArtinGaloisProofs.F13_zero.rho_one (hUu j) hd, Matrix.one_apply_eq]]
  rw [← hroots Φ hΦ, ArtinGaloisProofs.F13_zero.sum_roots hU Φ]
  simp only [ArtinGalois.Fam.hp, Multiset.map_map, Function.comp_def, h1 Φ g hg, mul_one]
  rfl

end ArtinGaloisProofs.AnchorClassicalPoint
