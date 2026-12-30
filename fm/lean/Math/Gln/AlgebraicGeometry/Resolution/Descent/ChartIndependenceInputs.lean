import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.ConstCodimCriterion
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Descent.AffineSpaceOrigin
import Gln.AlgebraicGeometry.Resolution.Descent.ChartIndependence
import Gln.AlgebraicGeometry.Resolution.Descent.GoodChart
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem locallyConstCodimGivesConstantCodim : LocallyConstCodimGivesConstantCodim.{u} := by
  intro k _ X X' q _ τ _ c h
  exact hasConstantCodim_of_local_smooth_model q τ c h

theorem linEmbsLocallyConstCodim (hsm : AffineSpaceIsSmooth.{u}) :
    LinEmbsLocallyConstCodim.{u} := by
  intro k _ n m
  exact ⟨locallyConstCodim_linEmbLeft hsm k n m, locallyConstCodim_linEmbRight hsm k n m⟩

theorem isGoodDatumInvariant_embeddedRuleOfPrinc_of_inputs (Alg : PrincAlg.{u})
    (hAlg : IsPrincAlg Alg) (hw : ChartExtractionWorks Alg) (hsm : AffineSpaceIsSmooth.{u})
    (hcmp : TwoEmbeddingsComparable.{u}) :
    (embeddedRuleOfPrinc Alg hw).IsGoodDatumInvariant :=
  isGoodDatumInvariant_embeddedRuleOfPrinc Alg hAlg hw hsm hcmp
    locallyConstCodimGivesConstantCodim (linEmbsLocallyConstCodim hsm)

end Hironaka

end
