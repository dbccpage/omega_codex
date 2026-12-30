import Gln.GaussianModel.AbcAndZeta.Zeta.ExplicitFormula.Defs
import Gln.GaussianModel.AbcAndZeta.Zeta.ExplicitFormula.LocalPrimeSide
import Gln.GaussianModel.AbcAndZeta.Zeta.ExplicitFormula.StepApproximation
later_mathlib

open Set MeasureTheory Mellin ModP FiltrationCone

noncomputable section

namespace ExplicitFormula.Ladder

variable {G γ : Type} [DecidableEq G] {N : ℕ} {q top : ℝ} (T : Ladder G N q) (n : Fin N → ℕ)

def count (τ : G) : ℝ → ℕ := ∑ i with T.sheet i = τ, windowCount q (T.scale i) (n i)

def windowProfile (i : Fin N) (k : γ × G) : DigitProfile :=
  if T.sheet i = k.2 then windowStack q (T.scale i) (n i) else 0

theorem sum_lebesgueWeight_windowProfile [Fintype G] [Fintype γ] (i : Fin N) :
    ∑ k : γ × G, lebesgueWeight (T.windowProfile n i k) =
      Fintype.card γ * lebesgueWeight (windowStack q (T.scale i) (n i)) := by
  have zero : lebesgueWeight 0 = 0 := by simp [lebesgueWeight]
  simp [windowProfile, apply_ite lebesgueWeight, zero, Fintype.sum_prod_type]

theorem isIndicatorSum_count (τ : G) :
    IsIndicatorSum q (∑ i with T.sheet i = τ, n i) (T.count n τ) :=
  .sum fun i _ => isIndicatorSum_windowCount (T.scale_pos i)

variable (hq : 2 ≤ q)
include hq

theorem isSupportedIn_windowProfile (i : Fin N) (k : γ × G) :
    (T.windowProfile n i k).IsSupportedIn (n i) (T.scale i) (2 * q * T.scale i) :=
  (DigitProfile.isSupportedIn_ofCount (measurable_windowCount ..)
    (isIndicatorSum_windowCount (T.scale_pos i)).apply_le
    (support_windowCount hq (T.scale_pos i))).of_le (by grind [windowProfile, zero_le])

theorem isBoundedCount (wide : ∀ i, 2 * q * T.scale i ≤ top) (τ : G) :
    IsBoundedCount (T.count n τ) (∑ i, n i) top where
  measurable := (T.isIndicatorSum_count n τ).measurable
  le μ := by grw [(T.isIndicatorSum_count n τ).apply_le, Finset.filter_subset]
  support_subset μ ne := by
    obtain ⟨i, -, ne⟩ : ∃ i, T.sheet i = τ ∧ windowCount q (T.scale i) (n i) μ ≠ 0 := by
      simpa [count] using ne
    exact Ioc_subset_Ioc (T.one_le_scale (one_le_two.trans hq) i) (wide i)
      (support_windowCount hq (T.scale_pos i) ne)

theorem sum_windowProfile : ∑ i, T.windowProfile n i =
    fun k : γ × G => .ofCount (T.count n k.2) (T.isIndicatorSum_count n k.2).measurable := by
  ext k j μ : 3
  let S : Finset (Fin N) := {i | T.sheet i = k.2}
  let f (i) := windowCount q (T.scale i) (n i) μ
  suffices ∑ i ∈ S, (if j < f i then 1 else 0 : NNReal) = if j < ∑ i ∈ S, f i then 1 else 0 by
    simpa [windowProfile, count, ← Finset.sum_filter, DigitProfile.sum_apply,
      DigitProfile.ofCount_apply, -Finset.sum_boole] using this
  by_cases! none : ∀ i ∈ S, f i = 0
  · rw [Finset.sum_eq_zero none, Finset.sum_eq_zero (by simp +contextual [none])]
    simp
  obtain ⟨i₀, on_sheet, ne⟩ := none
  have others (i) (_ : i ∈ S) (ne' : i ≠ i₀) : f i = 0 := by_contra fun ne'' => by
    have mem := support_windowCount hq (T.scale_pos i₀) ne
    have mem' := support_windowCount hq (T.scale_pos i) ne''
    have apart {i j : Fin N} (lt : i < j) : 2 * q * T.scale i ≤ T.scale j :=
      T.mul_scale_le (one_le_two.trans hq) lt
    rcases ne'.lt_or_gt.imp apart apart with le | le <;> linarith [mem.1, mem.2, mem'.1, mem'.2]
  rw [Finset.sum_eq_single_of_mem i₀ on_sheet others,
    Finset.sum_eq_single_of_mem i₀ on_sheet (by simp +contextual [others])]

variable [Fintype G] [Group G] {n} (hn : ∀ i, 1 < n i)
include hn

theorem primeSide_le_sum_correlation_count {B : ℕ} (wide : ∀ i, 2 * q * T.scale i ≤ B)
    {Λ : G → ℕ → ℝ} (hΛ : ∀ σ m, 0 ≤ Λ σ m) :
    primeSide Λ (T.trapezoidSum (n · - 1)) ≤
      ∑ σ, ∑ m ∈ Finset.Iic B, Λ σ m * correlation (T.count n · ·) (.mulLeft σ) m := by
  have counts := T.isBoundedCount n hq wide
  have nonneg (τ μ) : 0 ≤ T.trapezoidSum (n · - 1) τ μ := Finset.sum_nonneg fun i _ =>
    mul_nonneg (by simpa using (hn i).le) (trapezoid_nonneg ..)
  have le (τ μ) : T.trapezoidSum (n · - 1) τ μ ≤ T.count n τ μ := by
    simpa [trapezoidSum, count] using Finset.sum_le_sum fun i _ =>
      mul_trapezoid_le_windowCount hq (T.scale_pos i) (hn i) μ
  exact primeSide_le_sum hΛ nonneg le (fun τ μ => Nat.cast_le.2 ((counts τ).le μ))
    (fun τ => measurable_from_top.comp (counts τ).measurable)
    fun τ μ ne => (counts τ).support_subset (Nat.cast_ne_zero.1 ne)

end ExplicitFormula.Ladder
