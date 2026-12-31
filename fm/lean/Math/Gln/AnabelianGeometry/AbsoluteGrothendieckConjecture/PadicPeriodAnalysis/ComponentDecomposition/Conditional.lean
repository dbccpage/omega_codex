import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.GroupRing

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem subfieldGroupRingComponentBound_thm (S : W4Base p Cp G) (happ : exponentIntegerApprox S) : SubfieldGroupRingComponentBound S :=
  subfieldGroupRingComponentBound_of S (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.spectralNormBasicProps_holds S) (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation.smallTranslationIsometry_holds S)
    (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.fixedLevelComponentBound_holds S) (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters.charactersNearOneAreExp_holds S) happ

theorem Dec_final (S : W4Base p Cp G) (happ : exponentIntegerApprox S) (hlift : componentBoundLiftToTate S)
    (apply_eq_root_pow_mul : KummerSupNormMultiplicative S) : gaussFieldComponentBound S :=
  hlift apply_eq_root_pow_mul (subfieldGroupRingComponentBound_thm S happ)

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
