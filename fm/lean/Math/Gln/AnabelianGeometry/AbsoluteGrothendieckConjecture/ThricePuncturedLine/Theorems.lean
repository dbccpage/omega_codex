import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.MarkedExtensionRigidity.ProjectiveLineInstance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.MarkedExtensionRigidity.ConjugatePlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.DecompositionGroupSurjectivity.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.TameInertia.RegularPrimes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.TameInertia.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.DecompositionGroups.ConjugatePlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.DecompositionGroups.ResidueSurjectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.DecompositionGroups.EmbeddingStabilizer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.LocalRestriction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.MobiusNormalization.Main

namespace AbsoluteGrothendieck.ThricePuncturedLine

theorem thricePuncturedLine_Reg : RegularityStatement := tameInertia_reg
theorem thricePuncturedLine_Cj_holds : PlacesConjugateOfRestrictEq := placesConjugateOfRestrictEq_holds
theorem residueAction_holds : Res_Cut := residueSurjectivity_holds
theorem compatibleRootsOfUnityExist_holds : CompatibleRootsOfUnityExist := exists_compatible_rootsOfUnity ℚ

section
variable (l : ℕ) [Fact l.Prime]
theorem embeddingStabilizer_holds₂ : Stab_Cut l := embeddingStabilizer_holds l
theorem tameInertia_holds : Tame_Cut l := tameInertia_of_residueAction l residueAction_holds
theorem thricePuncturedLine_LA_holds : LocalRestrictionTheorem l := localRestrictionTheorem_holds l
theorem mobiusThreePointNormalization_holds : MobiusThreePointNormalization l := lb_main l
theorem markedExtensionUnramified_holds : MarkedExtensionUnramifiedOutsidePrime l := markedExtensionUnramified_of_tame (tameInertia_holds l)
theorem decompositionGroupSurjects_holds : DecompositionGroupSurjects l := on_main l (places_over_prime_conj_cyclotomic l)
theorem regularPrimeTheorem_holds : RegularPrimeTheorem l := regularPrimeTheorem_of_inputs (tameInertia_holds l) (decompositionGroupSurjects_holds l) (embeddingStabilizer_holds₂ l) (thricePuncturedLine_LA_holds l) (mobiusThreePointNormalization_holds l)
theorem threePointLineInstance_holds : ThreePointLineInstance l := threePointLineInstance_of_normalization (mobiusThreePointNormalization_holds l)
theorem threePointLineConverse_holds : ThreePointLineConverse l := threePointLineConverse_of_normalization (mobiusThreePointNormalization_holds l)
end

theorem threePointLineSmallPrimes_holds : ThreePointLineSmallPrimes := by
  intro l _ h
  rcases h with rfl | rfl | rfl
  · exact regularPrimeTheorem_holds 3 (by norm_num) thricePuncturedLine_Reg.1
  · exact regularPrimeTheorem_holds 5 (by norm_num) thricePuncturedLine_Reg.2.1
  · exact regularPrimeTheorem_holds 7 (by norm_num) thricePuncturedLine_Reg.2.2

end AbsoluteGrothendieck.ThricePuncturedLine
