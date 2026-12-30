import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.EquivariantFunctionals
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.BaseDataFunctionals

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

theorem equivariantCoordinateFunctionals_main (p : ℕ) (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L]
    [CompleteSpace L] [IsAlgClosed L] [CharZero L] : equivariantCoordinateFunctionals p L := equivariantCoordinateFunctionals_thm p L

theorem baseEquivariantFunctionals_thm {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) : baseEquivariantFunctionals S :=
  equivariantCoordinateFunctionals_thm p Cp S.K' S.C S.Ph0 S.H' S.F' (S.d + S.m2) S.y S.Hgen G (S.d + 1) S.ta
    (Fact.out) S.norm_p S.K'_closed S.K'_discrete S.KPrimeExtensionsTotallyRamified S.C_closed S.K'_le_C S.C_alg
    S.C_dense S.y_ne S.y_indep S.y_monomial S.Ph0_closed S.Ph0_gen S.Ph0_dense S.HgenIsAlgebraic S.H'_eq
    S.H'_reg S.F'_closed S.H'_le_F' S.C_le_F' S.F'_dense S.isom S.H'_fix S.C_stable S.F'_stable
    S.pointCoordMem S.tau_linearIndependent

end AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases
