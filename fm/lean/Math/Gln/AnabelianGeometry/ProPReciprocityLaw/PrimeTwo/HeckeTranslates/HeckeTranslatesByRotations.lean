import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Products.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.HorizontalHomomorphisms
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.MumfordIsogenyTheorem
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.NearbyHeckeTranslate
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.KoizumiFormula
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.SymplecticApproximationOfInertia
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.PoincareRecurrence
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.ReturnOfTranslates
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.UnitaryEndomorphisms
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.ConjugatesAndProducts

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Hecke

theorem heckeTranslatesByRotationsExist₂ {ι : ℂ ≃+* ℂ_[2]} (exist : TransportsExist ι) (regular : TransportsAreRegular ι)
    (near : TransportsAreNear ι) (converge : JetsConverge ι) (determined : TransportsAreDetermined ι)
    (apart : Model.OddPointsAreApart ι) (composites : Two.Comparison.CompositesAreCrystalline ι)
    {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) : HeckeTranslatesByRotationsExist ι l (IsCrystalline ι) :=
  have conjugates := goodReductionOfConjugate (ι : ℂ →+* ℂ_[2]) norm_three_eq_one
  have products := Two.Count.productFacts ι
  heckeTranslatesByRotationsExist_of_translates regular products conjugates composites
    (translatesReturn (thetaPoincareRecurrence cubicThetaRelation (koizumiFormula ι)) (markingsExist ι) mumfordIsogenyFormula exist regular
      near apart (thetaIsBounded _ norm_three_eq_one) conjugates products)
    (homsAreHorizontal regular products (unitaryEndomorphismsAreHorizontal₂ mumfordIsogenyFormula converge determined regular)) hl

end MainClauses.AnabelianReciprocity.ProP.Two.Hecke
