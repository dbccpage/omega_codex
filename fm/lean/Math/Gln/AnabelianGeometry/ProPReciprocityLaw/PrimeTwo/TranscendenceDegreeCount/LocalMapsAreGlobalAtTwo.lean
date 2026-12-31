import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ColumnIndependence.AlmostAlgebraicIndependence
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.InertiaConjugates.FramesAndColumns
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Forest.LocalMapsAreGlobal
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.HilbertIrreducibility.PadicApproximation
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.LargeMonodromyPartners.Existence
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Periods.PeriodSideAtTwo
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Products.PeriodBoundOnSeveralDiscs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Count

structure SmallDiscFacts (ι : ℂ ≃+* ℂ_[2]) : Prop where
  bound : SmallDisc.OneDiscBound ι
  chart : SmallDisc.SeparatingChartExists ι
  transports : TransportsExist ι
  regular : TransportsAreRegular ι
  transcendental : TranscendentalPointsExist ι
  frames : FramesExist
  homs : HomsAreAlgebraic
  rotations : HeckeTranslatesByRotationsExist ι 3 (IsCrystalline ι)
  laws : Two.Comparison.CrystallineLaws ι
  unique : Two.Comparison.CrystallineIsUnique ι
  compares : Two.Comparison.CrystallineCompares ι

theorem localMapsAreGlobalAtTwo {ι : ℂ ≃+* ℂ_[2]} (hilbert : Hilbert.HilbertIrreducibility) (core : MumfordTateTateForms.CoreGen)
    (H : SmallDiscFacts ι) : LocalMapsAreGlobalAtTwo ι := by
  have columns := conjugatesHaveColumns_of (by norm_num) H.rotations H.laws H.unique H.compares H.frames H.homs H.chart
    (goodReductionOfConjugate _ norm_three_eq_one)
  exact localMapsAreGlobalAtTwo_of core (periodSide_of (by norm_num) columns
    { H with
      partners := nearbyPartnersExist_of_hilbertApproximates (hilbert.approximates ι)
      products := productFacts ι
      bound := smallDiscBound_of H.regular H.bound }) columnsAreIndependent

end MainClauses.AnabelianReciprocity.ProP.Two.Count
