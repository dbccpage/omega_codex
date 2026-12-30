import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.Main

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def liePolyComponentsExpDense (S : W4Base p Cp G) (C1 : Subfield Cp) : Prop :=
  ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (s : Finset (padicRationalSpace p S.h)) (g : padicRationalSpace p S.h → S.PS),
      (∀ a ∈ s, a ∈ S.lat n ∧ g a ∈ lieCoordPolySubring S C1) →
      (∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b) →
      ∀ ε : ℝ, 0 < ε → ∃ (s' : Finset (padicRationalSpace p S.h)) (c : padicRationalSpace p S.h → Cp), s ⊆ s' ∧
        (∀ v ∈ s', v ∈ S.lat n ∧ c v ∈ C1) ∧
        (∀ a ∈ s, expSumComponentAt S s' c a ∈ S.PolydiscTateAlgebra ⊤ ∧ S.gauss (g a - expSumComponentAt S s' c a) ≤ ε) ∧
        ∑ a ∈ s, S.mono a (expSumComponentAt S s' c a) = ∑ v ∈ s', S.mono v (MvPowerSeries.C (c v))

theorem componentBoundLiePoly_of (S : W4Base p Cp G) (hW : W4Norm S) (hmono : S.taAreMonomialVariables)
    (hDC : SubfieldGroupRingComponentBound S) (C1 : Subfield Cp) (hC1c : IsClosed (C1 : Set Cp)) (hCC1 : S.C ≤ C1)
    (hC1F' : C1 ≤ S.F') (hmo : TaMonomialOverSubfield S C1) (hden : liePolyComponentsExpDense S C1) :
    ∃ K : ℝ, 0 ≤ K ∧ componentBoundLiePoly S C1 K := by
  obtain ⟨K, hK⟩ := hDC hW hmono
  refine ⟨max K 0, le_max_right _ _, fun n hT s g hg hdist => ?_⟩
  refine gauss_le_mul_snorm_of_approx S n s g (fun a ha => ⟨(hg a ha).1, lieCoordPolySubring_le S C1 (hg a ha).2⟩)
    (max K 0) (le_max_right _ _) fun ε hε => ?_
  obtain ⟨s', c, hss', hs', happ, hsum⟩ := hden n hT s g hg hdist ε hε
  refine ⟨fun b => expSumComponentAt S s' c b, fun a ha => happ a ha, fun a ha => ?_⟩
  simp only
  rw [hsum]
  exact (hK C1 hC1c hCC1 hC1F' hmo n hT s' c (fun v hv => (hs' v hv).1)
    (fun v hv => (hs' v hv).2) a (hss' ha)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_nonneg₂ S _))

theorem componentBoundLiePolyOfGroupRing_of (S : W4Base p Cp G)
    (hmo : S.taAreMonomialVariables → TaMonomialOverSubfield S (closedGaussVariableField S))
    (hden : W4Norm S → S.taAreMonomialVariables → liePolyComponentsExpDense S (closedGaussVariableField S)) : componentBoundLiePolyOfGroupRing S :=
  fun hW hmono _ hDC => componentBoundLiePoly_of S hW hmono hDC (closedGaussVariableField S) (closedGaussVariableField_closed S)
    (C_le_C1 S) ((closedGaussVariableField_le_E S).trans (closedBaseFunctionField_le_F' S)) (hmo hmono) (hden hW hmono)

theorem Lift_thm' (S : W4Base p Cp G) (hfin : componentBoundFiniteExtension S)
    (hmo : S.taAreMonomialVariables → TaMonomialOverSubfield S (closedGaussVariableField S))
    (hden : W4Norm S → S.taAreMonomialVariables → liePolyComponentsExpDense S (closedGaussVariableField S)) : componentBoundLiftToTate S :=
  Lift_thm S hfin (componentBoundLiePolyOfGroupRing_of S hmo hden)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
