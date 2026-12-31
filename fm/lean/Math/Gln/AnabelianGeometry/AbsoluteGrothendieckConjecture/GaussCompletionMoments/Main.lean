import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MomentsStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.RationalityCriterion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.DerivationExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.MomentsPart02

noncomputable section

theorem interKerPartialEqSubfield_thm : interKerPartialEqSubfield := by
  intro K _ _ _ _ hK d J
  exact ker_gaussCompletionPderiv_eq_omitVarsClosure hK J

theorem fullConstantsEqBase_thm : fullConstantsEqBase := by
  intro K _ _ _ _ hK d f hf
  exact exists_const_of_forall_gaussCompletionPderiv_eq_zero hK f hf

theorem polynomialOfPartialPowEqZero_thm : polynomialOfPartialPowEqZero := by
  intro K _ _ _ _ hK d j N f hf
  exact poly_of_iterate hK j N f hf

theorem rationalOfSeparatelyRational_thm : rationalOfSeparatelyRational := by
  intro K _ _ _ _ hK d f hf
  exact rationalOfSeparatelyRational_var hK f hf

theorem partialsExtendToGalois_thm : partialsExtendToGalois := by
  intro K _ _ _ _ _ d HH _ _ _ _ j
  exact partialsExtendToGalois_var HH j

theorem momentsRationality_thm : momentsRationality := by
  intro K _ _ _ _ hK d HH _ _ _ _ D' hD' Y _ u M hinj hu0 hne hM0 hperm hM hdu Γ _ x hx hAb
  have h : isMomentData K d HH D' u M x 0 :=
    ⟨hD', hinj, hu0, hne, hM0, hperm, hM, hdu, hx, hAb⟩
  exact ⟨fun m => exists_rationalFunction_eq_coeff_prod_linear_forms hK D' u M x h m, fun y j => gaussCompletionMoments_lemma3 hK D' u M x h y j,
    fun y => gaussCompletionMoments_lemma1 hK D' u M x h y⟩

end
