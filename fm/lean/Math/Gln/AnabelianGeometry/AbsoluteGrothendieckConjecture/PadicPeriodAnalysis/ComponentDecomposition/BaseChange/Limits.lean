import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SpectralNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.CoefficientDensity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.SpectralNormProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.Quotients

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem sum_mono_sub_sum_mono (S : W4Base p Cp G) (s : Finset (padicRationalSpace p S.h))
    (f g : padicRationalSpace p S.h → S.PS) :
    (∑ b ∈ s, S.mono b (g b)) - ∑ b ∈ s, S.mono b (f b) = ∑ b ∈ s, S.mono b (g b - f b) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => (mono_sub S b (g b) (f b)).symm

theorem gauss_le_mul_snorm_of_approx (S : W4Base p Cp G) (n : ℕ) (s : Finset (padicRationalSpace p S.h))
    (f : padicRationalSpace p S.h → S.PS) (hf : ∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra ⊤) (K : ℝ) (hK0 : 0 ≤ K)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ g : padicRationalSpace p S.h → S.PS,
      (∀ a ∈ s, g a ∈ S.PolydiscTateAlgebra ⊤ ∧ S.gauss (f a - g a) ≤ ε) ∧
      ∀ a ∈ s, S.gauss (g a) ≤ K * S.snorm (∑ b ∈ s, S.mono b (g b))) :
    ∀ a ∈ s, S.gauss (f a) ≤ K * S.snorm (∑ b ∈ s, S.mono b (f b)) := by
  intro a ha
  set X := ∑ b ∈ s, S.mono b (f b) with hXdef
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < ε / (1 + K) := div_pos hε (by linarith)
  obtain ⟨g, hg, hgK⟩ := happrox (ε / (1 + K)) hδ
  set Y := ∑ b ∈ s, S.mono b (g b) with hYdef
  have hX : X ∈ S.A n ⊤ := sum_mem_A S s f hf
  have hY : Y ∈ S.A n ⊤ := sum_mem_A S s g fun b hb => ⟨(hf b hb).1, (hg b hb).1⟩
  have hYX : S.snorm (Y - X) ≤ ε / (1 + K) := by
    rw [hYdef, hXdef, sum_mono_sub_sum_mono]
    refine snorm_sum_mono_le S s _ (fun b hb => sub_mem (hg b hb).1 (hf b hb).2) hδ.le
      fun b hb => ?_
    rw [← neg_sub, gauss_neg]
    exact (hg b hb).2
  have hYle : S.snorm Y ≤ max (S.snorm X) (ε / (1 + K)) := by
    have h := snorm_add S hX (sub_mem hY hX)
    rw [add_sub_cancel] at h
    exact h.trans (max_le_max le_rfl hYX)
  have hfa : S.gauss (f a) ≤ max (S.gauss (f a - g a)) (S.gauss (g a)) := by
    have h := gauss_add_le_max S (sub_mem (hf a ha).2 (hg a ha).1) (hg a ha).1
    rwa [sub_add_cancel] at h
  have hsX := snorm_nonneg₂ S X
  have key : K * max (S.snorm X) (ε / (1 + K)) ≤ K * S.snorm X + K * (ε / (1 + K)) := by
    rcases le_total (S.snorm X) (ε / (1 + K)) with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith [mul_nonneg hK0 hδ.le]
  have hsum : ε / (1 + K) + K * (ε / (1 + K)) = ε := by
    field_simp
  calc S.gauss (f a) ≤ max (S.gauss (f a - g a)) (S.gauss (g a)) := hfa
    _ ≤ max (ε / (1 + K)) (K * max (S.snorm X) (ε / (1 + K))) :=
        max_le_max (hg a ha).2 ((hgK a ha).trans (mul_le_mul_of_nonneg_left hYle hK0))
    _ ≤ K * S.snorm X + ε := by
        refine max_le ?_ ?_
        · nlinarith [mul_nonneg hK0 hsX, mul_nonneg hK0 hδ.le]
        · nlinarith [mul_nonneg hK0 hsX, mul_nonneg hK0 hδ.le]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
