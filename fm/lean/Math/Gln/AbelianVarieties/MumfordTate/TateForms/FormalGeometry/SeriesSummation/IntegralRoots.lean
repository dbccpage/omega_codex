import Mathlib

open MvPowerSeries
noncomputable section
namespace MumfordTateTateForms.LG

def IntegralPowerSeries₂ (F : Type) [NormedField F] [IsUltrametricDist F] (n : ℕ) :
    Subring (MvPowerSeries (Fin n) F) where
  carrier := {f | ∀ e, ‖coeff e f‖ ≤ 1}
  mul_mem' := by
    intro f g hf hg
    simp only [Set.mem_setOf_eq] at *
    intro e
    classical
    rw [coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun p _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)
  one_mem' := by
    simp only [Set.mem_setOf_eq]
    intro e
    classical
    rw [coeff_one]
    split_ifs <;> simp
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_setOf_eq] at *
    intro e
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf e) (hg e))
  zero_mem' := by simp
  neg_mem' := by
    intro f hf
    simp only [Set.mem_setOf_eq] at *
    intro e
    rw [map_neg, norm_neg]
    exact hf e

theorem mem_integralPowerSeries_iff {F : Type} [NormedField F] [IsUltrametricDist F] {n : ℕ}
    (f : MvPowerSeries (Fin n) F) : f ∈ IntegralPowerSeries₂ F n ↔ ∀ e, ‖coeff e f‖ ≤ 1 := Iff.rfl

theorem eval_mem_integralPowerSeries {F : Type} [NormedField F] [IsUltrametricDist F] {n : ℕ}
    (A : Polynomial (MvPowerSeries (Fin n) F)) (hA : ∀ k, A.coeff k ∈ IntegralPowerSeries₂ F n)
    (x : MvPowerSeries (Fin n) F) (hx : x ∈ IntegralPowerSeries₂ F n) : A.eval x ∈ IntegralPowerSeries₂ F n := by
  rw [Polynomial.eval_eq_sum_range]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hA i) (Subring.pow_mem _ hx i)

theorem coeff_mul_of_lower_coeff_eq_zero₃ {σ R : Type} [CommRing R] {d : σ →₀ ℕ} (f g : MvPowerSeries σ R)
    (hg : ∀ e, e < d → coeff e g = 0) : coeff d (f * g) = constantCoeff f * coeff d g := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, d)]
  · rw [coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hb : b ≤ d := by rw [← hab]; exact le_add_self
    rcases hb.lt_or_eq with hb | hb
    · simp [hg b hb]
    · subst hb
      have ha : a = 0 := by simpa using hab
      subst ha
      exact absurd rfl hne
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add d)) h

theorem coeff_mul_sq_eq_zero_of_lower_coeff {σ R : Type} [CommRing R] {d : σ →₀ ℕ} (hd0 : 0 < d)
    (k g : MvPowerSeries σ R) (hg : ∀ e, e < d → coeff e g = 0) :
    coeff d (k * (g * g)) = 0 := by
  classical
  have hsq : ∀ e, e ≤ d → coeff e (g * g) = 0 := by
    intro e he
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h2 : p.1 + p.2 ≤ d := hp ▸ he
    have ha : p.1 ≤ d := le_trans le_self_add h2
    by_cases ha' : p.1 < d
    · simp [hg _ ha']
    · have hpa : p.1 = d := (ha.lt_or_eq).resolve_left ha'
      rw [hpa] at h2
      have hb0 : p.2 = 0 := by simpa using h2
      have hb : p.2 < d := by rw [hb0]; exact hd0
      simp [hg _ hb]
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hb : p.2 ≤ d := by rw [← hp]; exact le_add_self
  rw [hsq _ hb, mul_zero]

theorem root_int {F : Type} [NormedField F] [IsUltrametricDist F] {n : ℕ} (A : Polynomial (MvPowerSeries (Fin n) F))
    (α : MvPowerSeries (Fin n) F) (hA : ∀ k d, ‖coeff d (A.coeff k)‖ ≤ 1) (h : A.eval α = 0) (h₀ : ‖constantCoeff α‖ ≤ 1)
    (h₁ : ‖constantCoeff (A.derivative.eval α)‖ = 1) (d : Fin n →₀ ℕ) : ‖coeff d α‖ ≤ 1 := by
  classical
  refine WellFoundedLT.induction (motive := fun d => ‖coeff d α‖ ≤ 1) d ?_
  intro d ih
  rcases eq_or_ne d 0 with rfl | hd
  · rwa [coeff_zero_eq_constantCoeff_apply]
  have hd0 : (0 : Fin n →₀ ℕ) < d := lt_of_le_of_ne zero_le (Ne.symm hd)
  set β : MvPowerSeries (Fin n) F := fun e => if e < d then coeff e α else 0 with hβdef
  have hβ : ∀ e, coeff e β = if e < d then coeff e α else 0 := fun e => coeff_apply β e
  set ε := α - β with hεdef
  have hε : ∀ e, e < d → coeff e ε = 0 := fun e he => by simp [hεdef, hβ, he]
  have hεd : coeff d ε = coeff d α := by simp [hεdef, hβ]
  have hβS : β ∈ IntegralPowerSeries₂ F n := (mem_integralPowerSeries_iff β).2 fun e => by
    rw [hβ]
    split_ifs with he
    · exact ih e he
    · simp
  have hc : constantCoeff (A.derivative.eval β) = constantCoeff (A.derivative.eval α) := by
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub α β A.derivative
    rw [← hεdef] at hq
    have h0 : constantCoeff ε = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact hε 0 hd0
    have h3 := congrArg constantCoeff hq
    rw [map_sub, map_mul, h0, zero_mul, sub_eq_zero] at h3
    exact h3.symm
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion A β ε
  rw [show β + ε = α by rw [hεdef]; abel, h] at hk
  have hk' := congrArg (coeff d) hk
  rw [map_zero, map_add, map_add, coeff_mul_of_lower_coeff_eq_zero₃ _ _ hε, hεd, pow_two,
    coeff_mul_sq_eq_zero_of_lower_coeff hd0 k ε hε, add_zero, hc] at hk'
  have hX : ‖coeff d (A.eval β)‖ ≤ 1 :=
    (mem_integralPowerSeries_iff _).1 (eval_mem_integralPowerSeries A (fun k => (mem_integralPowerSeries_iff _).2 (hA k)) β hβS) d
  have h4 : ‖constantCoeff (A.derivative.eval α) * coeff d α‖ ≤ 1 := by
    rw [eq_neg_of_add_eq_zero_right hk'.symm, norm_neg]
    exact hX
  rwa [norm_mul, h₁, one_mul] at h4

end MumfordTateTateForms.LG
