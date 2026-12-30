import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.ExponentialSecondOrder
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.ExponentialDensity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerEmbedding

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
  AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

lemma linearFormSeries_mem (lam : Fin S.g → Cp) : linearFormSeries S lam ∈ S.PolydiscTateAlgebra ⊤ :=
  sum_mem fun j _ => mul_mem (C_mem_restricted_top S _)
    (by
      have : (MvPowerSeries.X j : S.PS) = MvPowerSeries.monomial (Finsupp.single j 1) 1 := rfl
      rw [this]
      exact Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_monomial S.rad _ 1,
        show ∀ I, MvPowerSeries.coeff I _ ∈ (⊤ : Subfield Cp) from fun _ => Subfield.mem_top _⟩)

theorem w_approx_linForm (C1 : Subfield Cp) (t : padicRationalSpace p S.h) :
    isExpCombinationLimit S C1 (linearFormSeries S (S.lin t)) := by
  classical
  refine ⟨linearFormSeries_mem S _, fun ε hε => ?_⟩
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, ⟨∅, 0, by simp, by simp⟩, ?_⟩
    have h0 : linearFormSeries S (S.lin 0) = 0 := by
      rw [linearFormSeries, aedeca_lin_zero]; simp
    rw [h0, sub_zero, gauss_zero₂]; exact hε.le
  obtain ⟨k, hk, hest⟩ := w_lin_approx (S := S) t ε hε
  set q : Cp := ((p : Cp) ^ k)⁻¹ with hq
  have hpk0 : p ^ k • t ≠ 0 := by
    intro h
    apply ht
    have h' : ((p ^ k : ℕ) : ℚ_[p]) • t = 0 := by rw [Nat.cast_smul_eq_nsmul]; exact h
    rcases smul_eq_zero.mp h' with h1 | h1
    · exact absurd h1 (by exact_mod_cast pow_ne_zero k hp.out.ne_zero)
    · exact h1
  have hqC : q ∈ C1 := inv_mem (pow_mem (natCast_mem C1 p) k)
  refine ⟨MvPowerSeries.C q * S.expLin (S.lin (p ^ k • t)) +
      MvPowerSeries.C (-q) * S.expLin (S.lin 0), ⟨{p ^ k • t, 0},
      fun v => if v = 0 then -q else q, ?_, ?_⟩, ?_⟩
  · intro v hv
    rw [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨(mem_smallSubgroup_iff_mem_small S).mp hk, by beta_reduce; rw [if_neg hpk0]; exact hqC⟩
    · exact ⟨(mem_smallSubgroup_iff_mem_small S).mp (zero_mem _), by beta_reduce; rw [if_pos rfl]; exact neg_mem hqC⟩
  · rw [Finset.sum_insert (by simpa using hpk0), Finset.sum_singleton]
    beta_reduce
    rw [if_neg hpk0, if_pos rfl]
  · have e : linearFormSeries S (S.lin t) - (MvPowerSeries.C q * S.expLin (S.lin (p ^ k • t)) +
        MvPowerSeries.C (-q) * S.expLin (S.lin 0)) =
        -(MvPowerSeries.C q * (S.expLin (S.lin (p ^ k • t)) - 1) - linearFormSeries S (S.lin t)) := by
      rw [aedeca_lin_zero, aedeca_expLin_zero, map_neg]; ring
    rw [e, gauss_neg]
    exact hest

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
