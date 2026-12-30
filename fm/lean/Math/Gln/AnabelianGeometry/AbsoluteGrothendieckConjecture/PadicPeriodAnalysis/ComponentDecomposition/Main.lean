import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Statements.Invariants
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.GroupRingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Polynomials
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.SpectralNormProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Translation.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.ExponentApproximation

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem componentBoundIntExponents_thm (S : W4Base p Cp G) : componentBoundIntExponents S :=
  componentBoundIntExponents_of S (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.spectralNormBasicProps_holds S) (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation.smallTranslationIsometry_holds S)
    (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.fixedLevelComponentBound_holds S) (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters.charactersNearOneAreExp_holds S)

theorem componentBoundConstCoeff_of (S : W4Base p Cp G) (happ : exponentIntegerApprox S) : componentBoundConstCoeff S :=
  componentBoundConstCoeff_of_intExponents S (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.spectralNormBasicProps_holds S) happ (componentBoundIntExponents_thm S)

theorem gaussFieldComponentBound_of_liftToTate (S : W4Base p Cp G) (hcomp : componentBoundIntExponents S → SubfieldGroupRingComponentBound S)
    (hlift : componentBoundLiftToTate S) (apply_eq_root_pow_mul : KummerSupNormMultiplicative S) : gaussFieldComponentBound S :=
  hlift apply_eq_root_pow_mul (hcomp (componentBoundIntExponents_thm S))

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
