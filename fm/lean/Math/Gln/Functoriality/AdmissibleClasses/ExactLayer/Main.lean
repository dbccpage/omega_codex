import Gln.Functoriality.AdmissibleClasses.ExactLayer.StrongArtin
import Gln.Functoriality.AdmissibleClasses.ExactLayer.Sphericity
import Gln.Functoriality.AdmissibleClasses.ExactLayer.TotallyComplexFields
import Gln.Functoriality.AdmissibleClasses.ExactLayer.Induction
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
open NumberField
open AdmissibleField
namespace AdmissibleClasses.P.ExactLifts₂.ExactLiftAssembly
variable [AdmissibleFieldClass] [ExactLiftClassFrame]
variable (H : _root_.AdmissibleField.Prerequisites₂)
include H
theorem exactA : Exact := exact H ArchimedeanWeilGroup.infAll (lifts H) (exRes H) (exInd H) (t3A H)
theorem artinMatchingEverywhere_holds₂ : ArtinMatchingEverywhere := exArt H (xVA H)
theorem clause1 : ExactInductionClause := exactInductionClause_holds H (lifts H) (exactA H)
theorem clause6 : ExactBaseChangeClause := exactBaseChangeClause_holds H (lifts H) (exactA H)
theorem clause2 : TensorSupportClause := tensorSupportClause_holds H (weakTensorProductsExist_holds₂ H) (exactA H)
theorem clause3 : TemperedOfCongruentExponents := temperedOfCongruentExponents_holds H (congruenceClassTemperedness_holds H.I H.sym H.sh) (hasGoodPlaces_holds H) (finiteExponentInvariant_admissible H (t3A H)) (infiniteExponentInvariant_holds H)
theorem clause5 : ArtinCuspidalClause := artinCuspidalClause_holds H (strongArtin_of_trivial_on_class_member H) (artinMatchingEverywhere_holds₂ H) ArchimedeanWeilGroup.infAll
theorem dominance_on_unramified_lines : DominanceOverGaloisExtension := dominanceOverGaloisExtension_holds H (_root_.AdmissibleField.AdmissibleFieldTransfers.tensor_dominance_unramified_lines H) (_root_.AdmissibleField.AdmissibleFieldTransfers.tensor_products_of_sums H) (prescribedCharacterExists_of_prerequisites H) parameterRestrictionLaws_holds (lifts H) (exRes H) (t3A H) (weakTensorProductsExist_holds₂ H)
theorem dominance : DominanceOverAdmissible := dominanceOverAdmissible_holds H (galoisExtensionForPlace_holds H) (dominance_on_unramified_lines H) (lifts H) (exRes H) parameterRestrictionLaws_holds
theorem tenSp : TenOf := tenOf H (weakTensorProductsExist_holds₂ H) (t3A H) jensen_supportEqOfDominance_holds
theorem tensorExactOfMonodromyZero_holds₄ : TensorExactOfMonodromyZero := tensorExactOfMonodromyZero_holds₂ H (weakTensorProductsExist_holds₂ H) (exactA H) (dominance H) jensen_supportEqOfDominance_holds
theorem oneFinite : TemperedOfOneFinitePlace := temperedOfOneFinitePlace_holds₂ H (largestExponentGoodPlaces_holds H.I) (classPowersGoodPlaces_holds H.I) (hasGoodPlaces_holds H) (finiteExponentInvariant_admissible H (t3A H))
  (noTypeOneAtFinitePlace_holds₂ H (dominance H) (hgD H) (weakTensorProductsExist_holds₂ H) (largestExponentGoodPlaces_holds H.I) (hasGoodPlaces_holds H) (finiteExponentInvariant_admissible H (t3A H)))
theorem topInf (O : In.BaseFieldArchimedeanResults) : ArchimedeanExponentBound := top_statement_of_exact_lifts H O (lifts H) (exactA H)
theorem domInf (O : In.BaseFieldArchimedeanResults) : ArchimedeanDominanceAdmissible := infiniteDominanceAdmissible_holds H (infiniteDominanceUnbounded_of_archimedeanResults H O) (topInf H O) (lifts H) (exRes H) (exactA H) (weakTensorProductsExist_holds₂ H)
theorem oneInfinite (O : In.BaseFieldArchimedeanResults) : TemperedOfHalfIntegralExponents₂ := temperedOfOneInfinitePlace_holds H (largestExponentGoodPlaces_holds H.I) (classPowersGoodPlaces_holds H.I) (hasGoodPlaces_holds H) (infiniteExponentInvariant_holds H)
  (notAllExponentsQuarter_holds H (weakTensorProductsExist_holds₂ H) (congruenceClassTemperedness_holds H.I H.sym H.sh) (hasGoodPlaces_holds H) (infiniteExponentInvariant_holds H) (topInf H O) (domInf H O))
omit H
theorem mainClauseHypotheses_admissibleFieldClass (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : MainClauseHypotheses AdmissibleFieldClass.A :=
  have H := prerequisites_holds hG
  have k := k67 hG H
  ⟨clause1 H, clause6 H, clause5 H, tensorExactOfMonodromyZero_holds₄ H, clause3 H, symmetricPowerClause_holds H k (exactA H), k, oneFinite H, oneInfinite H (baseFieldArchimedeanResults_of_hypothesis hG), weakTensorProductsExist_holds₂ H,
    (exactA H).2⟩
end AdmissibleClasses.P.ExactLifts₂.ExactLiftAssembly
end
namespace AdmissibleClasses.P.W
theorem exactLiftPropertiesOfFrame_holds : ExactLiftPropertiesOfFrame := fun hG 𝒞 F => @ExactLifts₂.ExactLiftAssembly.mainClauseHypotheses_admissibleFieldClass ⟨𝒞, fun _ _ => True⟩ (@ExactLiftClassFrame.mk ⟨𝒞, fun _ _ => True⟩ F) hG
theorem tensorSphericalEverywhere_of_class (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) {𝒞 : CharactersWithLocalConditions.Fld → Prop} (F : Fr 𝒞) (k : CharactersWithLocalConditions.Fld) [NumberField k] (a : 𝒞 k) : _root_.AdmissibleField.In.TensorSphericalEverywhere k :=
  letI : AdmissibleFieldClass := ⟨𝒞, fun _ _ => True⟩
  haveI : ExactLiftClassFrame := ⟨F⟩
  ExactLifts₂.ExactLiftAssembly.tenSp (_root_.AdmissibleField.prerequisites_holds hG) k a (ExactLifts₂.ExactLiftAssembly.dominance (_root_.AdmissibleField.prerequisites_holds hG) k a)
end AdmissibleClasses.P.W
