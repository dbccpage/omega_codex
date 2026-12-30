import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.IntegerApproximation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.FromDensity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.FromGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.FiniteExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.VariablesFromLinearForms

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem almostInvariantApproximation_final {S : W4Base p Cp G} (N : W4Norm S) (hmono : S.taAreMonomialVariables) (D : LeafData S)
    (hT : openSubgroupLatticeActionStatement S) (hfin : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.componentBoundFiniteExtension S)
    (hden : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.expSumsGaussDense S (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.closedGaussVariableField S)) :
    ∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantApproximation D H :=
  almostInvariantApproximation_main N hmono D hT
    (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.gaussFieldComponentBound_of_lift_of_multiplicative S (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.Lift_final2 S hfin fun _ _ => hden)
      (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S))

theorem almostInvariantApproximation_final2 {S : W4Base p Cp G} (N : W4Norm S) (hmono : S.taAreMonomialVariables) (D : LeafData S)
    (hT : openSubgroupLatticeActionStatement S) (hfin : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.componentBoundFiniteExtension S) :
    ∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantApproximation D H :=
  almostInvariantApproximation_main N hmono D hT
    (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.gaussFieldComponentBound_of_lift_of_multiplicative S
      (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.Lift_gens S hfin fun _ _ => AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_gens_C1 S)
      (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S))

theorem almostInvariantApproximation_final3 {S : W4Base p Cp G} (N : W4Norm S) (hmono : S.taAreMonomialVariables) (D : LeafData S)
    (hT : openSubgroupLatticeActionStatement S)
    (hcb : ∀ F0 F : Subfield Cp, IsClosed (F0 : Set Cp) → S.C ≤ F0 → (∀ j, S.ta j ∈ F0) →
      IsClosed (F : Set Cp) → S.F' ≤ F → F0 ≤ F → AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.isFinitelySpannedOver F0 F →
      AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.spectralCoordBound S F0 F) :
    ∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantApproximation D H :=
  almostInvariantApproximation_final2 N hmono D hT (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.stepFin_of S hcb)

theorem almostInvariantTheoremMonomial_of_fin
    (hfin : ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
      [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
      (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MulSemiringAction G Cp] (S : W4Base p Cp G), AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.componentBoundFiniteExtension S) :
    almostInvariantTheoremMonomial := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S N hmono D hT
  exact almostInvariantApproximation_final2 N hmono D hT (hfin p Cp G S)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants
