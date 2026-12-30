import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.ExponentialEstimates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolynomialGaussNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.ExponentialNonPower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.CharacteristicPNonPower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.KummerAlgebraField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolydiscKummerField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.KummerLatticeQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.KummerLemma
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.VariablesFromLinearForms

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

theorem expSecondOrderEstimate_thm (L : Type*) [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
    (p : ℕ) : expSecondOrderEstimate L p := by
  intro hpr
  have := Fact.mk hpr
  exact expSecondOrderEstimate_of L hpr

theorem onePlusPowSmallBound_thm (L : Type*) [NormedField L] [IsUltrametricDist L] (p : ℕ) :
    onePlusPowSmallBound L p := by
  intro hpr
  have := Fact.mk hpr
  exact onePlusPowSmallBound_of L hpr

theorem onePlusPowLargeBound_thm (L : Type*) [NormedField L] [IsUltrametricDist L] (p : ℕ) :
    onePlusPowLargeBound L p := by
  intro hpr
  have := Fact.mk hpr
  exact onePlusPowLargeBound_of L hpr

theorem multiaffineNotPthPowerCharP_thm (k : Type*) [Field k] (p g : ℕ) : multiaffineNotPthPowerCharP k p g := by
  intro hpr hchar f hdeg hI q
  have := Fact.mk hpr
  exact multiaffineNotPthPowerCharP_of k f hdeg hI q

theorem expNotPthPower_thm (F L : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] (p g : ℕ) :
    expNotPthPower F L p g := by
  intro hpr hF rh hrh φ hG f hf hlo hhi z
  have := Fact.mk hpr
  exact expNotPthPower_of hF rh hrh φ hG f hf hlo hhi z

theorem kummerExpRootAdjoinIsField_thm (F L : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] (p g : ℕ) :
    KummerExpRootAdjoinIsField F L p g := by
  intro hpr hF rh hrh φ hG f hf hlo hhi
  have := Fact.mk hpr
  exact kummerExpRootAdjoinIsField_of hF rh hrh φ hG f hf hlo hhi

theorem kummerTheoryPGroup_thm (L : Type*) [Field L] (p : ℕ) : kummerTheoryPGroup L p :=
  kummerTheoryPGroup_of L p

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
