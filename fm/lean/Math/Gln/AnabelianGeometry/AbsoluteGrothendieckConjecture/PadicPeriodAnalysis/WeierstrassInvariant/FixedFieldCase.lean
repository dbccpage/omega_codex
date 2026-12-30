import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.RestrictionRingMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.GaussNormSpecialisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.FixedFieldFinite
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.NormalisedTrace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.Main

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.R

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem exists_trace_functionals_fixed_field : ∀ H : Subgroup G, IsOpen (H : Set G) →
    ∃ (A : ℝ) (l : Fin (S.d + 1) → Cp → Cp), tateTraceFunctionalProps S (S.fix H) H S.ta A l := by
  intro H hH
  obtain ⟨A, l, hl⟩ := baseEquivariantFunctionals_thm S
  exact traceFunctionalsExtendToFixed_thm S H hH (S.d + 1) S.ta A l (fun i => S.H'_le_F' (S.pointCoordMem i))
    fun j => ⟨(hl j).1, (hl j).2.1, (hl j).2.2.1, (hl j).2.2.2.1, (hl j).2.2.2.2.1,
      fun σ _ x hx => (hl j).2.2.2.2.2 σ x hx⟩

theorem R_of_Ev (hT : openSubgroupLatticeActionStatement S) (hEv : specializationProps S) : gaussFieldCharacterEstimate S :=
  gaussFieldCharacterEstimate_of_inputs S hT hEv (existsNormPreservingPoint_thm S) (fixedFieldClosedFinite_thm S) (exists_trace_functionals_fixed_field S)

theorem gaussFieldCharacterEstimate_of_tateCondition (hT : openSubgroupLatticeActionStatement S) : gaussFieldCharacterEstimate S :=
  R_of_Ev S hT (specializationProps_thm S)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.R
