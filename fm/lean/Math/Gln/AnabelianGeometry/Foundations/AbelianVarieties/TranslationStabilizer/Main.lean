import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TranslationStabilizer.PointOffZeros

noncomputable section

namespace PadicSections.G.ThetaVarieties

theorem s1_of (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hS0d : S0d) (hDv : Dv) (hS3 : S3)
    (hSx0 : PlaceDivisorThirteenthStatement) : S1 :=
  translationStabilizer_of_sectionNonzeroAtFixedTranslate hS0a hS0b hS0c (SectionNonvanishingTranslate.sectionNonzeroAtFixedTranslate_of hS0a hS0b hS0c hS0d hDv hS3 hSx0)

end PadicSections.G.ThetaVarieties
