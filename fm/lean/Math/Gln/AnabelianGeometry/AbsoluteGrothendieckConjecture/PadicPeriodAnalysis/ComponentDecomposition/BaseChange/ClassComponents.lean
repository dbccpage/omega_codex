import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.TwoStepReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.RestrictionExponential
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SmallExponentSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.CoefficientDensity

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem compAt_mem (S : W4Base p Cp G) (s' : Finset (padicRationalSpace p S.h)) (c : padicRationalSpace p S.h → Cp)
    (b : padicRationalSpace p S.h) (hc : ∀ v ∈ s', c v ∈ S.F') : expSumComponentAt S s' c b ∈ S.PolydiscTateAlgebra S.F' := by
  classical
  unfold expSumComponentAt
  refine sum_mem fun v hv => ?_
  rw [Finset.mem_filter] at hv
  refine mul_mem ?_ (AbsoluteGrothendieck.PadicPeriodAnalysis.R.expLin_lin_mem_OP S ((mem_closure_T S).1 hv.2))
  rw [← monomial_zero_eq_C_apply]
  exact monomial_mem_OP S 0 (hc v hv.1)

theorem sum_mono_expSumComponentAt (S : W4Base p Cp G) (s s' : Finset (padicRationalSpace p S.h)) (c : padicRationalSpace p S.h → Cp)
    (hdist : ∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b)
    (hcov : ∀ v ∈ s', ∃ a ∈ s, v - a ∈ AddSubgroup.closure S.T) :
    ∑ a ∈ s, S.mono a (expSumComponentAt S s' c a) = ∑ v ∈ s', S.mono v (C (c v)) := by
  classical
  have hterm : ∀ a v, v - a ∈ AddSubgroup.closure S.T →
      S.mono a (C (c v) * S.expLin (S.lin (v - a))) = S.mono v (C (c v)) := by
    intro a v hva
    rw [← mono_add_T S ((mem_closure_T S).1 hva), add_sub_cancel]
  have h1 : ∀ a, S.mono a (expSumComponentAt S s' c a) =
      ∑ v ∈ s', if v - a ∈ AddSubgroup.closure S.T then S.mono v (C (c v)) else 0 := by
    intro a
    unfold expSumComponentAt
    rw [mono_sum₂, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hva
    · exact hterm a v hva
    · rfl
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨a0, ha0, hva0⟩ := hcov v hv
  rw [Finset.sum_eq_single a0]
  · rw [if_pos hva0]
  · intro a ha hne
    rw [if_neg]
    intro hva
    apply hne
    refine hdist a ha a0 ha0 ?_
    have : a - a0 = (v - a0) - (v - a) := by abel
    rw [this]
    exact sub_mem hva0 hva
  · intro h; exact absurd ha0 h

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
