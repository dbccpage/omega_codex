import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.SwanIntegrand

open Complex MeasureTheory Set
open QuaternionForms QuaternionForms.Ram QuaternionForms.Local QuaternionForms.Local.Fields

namespace GeneralLinearForms.EpsilonFactors₂.Equal
open GeneralLinearForms.Local
variable {p : Nat.Primes} {J : Subgroup (WeilGroup p)} (hJ : Inertial J) {F G Θ : LG p → ℂ}
include hJ

theorem mean_congr {s} {f g : WeilGroup p → ℂ} (h : ∀ τ ∈ up (WeilGroup.ramificationGroup p) J s, f τ = g τ) :
    ∫ τ, f τ ∂prob (up (WeilGroup.ramificationGroup p) J s) = ∫ τ, g τ ∂prob (up (WeilGroup.ramificationGroup p) J s) :=
  integral_congr_ae ((ae_prob (hJ.filtration.compact s)).mono h)

theorem artin_congr (h : ∀ τ ∈ J, F (τ, 1) = G (τ, 1)) {β β' : Multiset ℂ} (c : β.card = β'.card) : artin J F β = artin J G β' := by
  have o : F 1 = G 1 := h 1 J.one_mem
  simp only [artin, swanIntegral, codim, o, c, fun s => mean_congr hJ (s := s) fun τ m => h τ (up_le m)]

theorem artin_sum {ι : Type} [Fintype ι] {F : ι → LG p → ℂ} (c : ∀ i, Continuous (F i)) (h : ∀ i, IntegrableOn (codim J (F i)) (Ioi 1)) (β : ι → Multiset ℂ) :
    artin J (∑ i, F i) (∑ i, β i) = ∑ i, artin J (F i) (β i) := by
  have e s : codim J (∑ i, F i) s = ∑ i, codim J (F i) s := by
    simp only [codim, Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => integrable_prob (hJ.filtration.compact s) (by have := c i; fun_prop), ← Finset.sum_sub_distrib, re_sum]
  simp only [artin, swanIntegral, e, integral_finsetSum _ fun i _ => h i]
  simp [Finset.sum_add_distrib, Multiset.card_sum]

theorem mean_zero {s τ} {c : ℂ} (m : τ ∈ up (WeilGroup.ramificationGroup p) J s) (c1 : c ≠ 1) (h : ∀ σ ∈ J, G (σ * τ, 1) = G (σ, 1) * c) : codim J G s = (G 1).re := by
  have := (integral_prob_mul_right (hJ.filtration.compact s) m fun σ => G (σ, 1)).symm.trans (mean_congr hJ fun σ n => h σ (up_le n))
  rw [integral_mul_const, eq_comm, mul_right_eq_self₀, or_iff_right c1] at this
  rw [codim, this, sub_zero]

theorem swan_twist_eq_mul {s₀ : ℝ} {n : ℕ} (s1 : 1 ≤ s₀) (hF : ∀ τ ∈ up (WeilGroup.ramificationGroup p) J s₀, ∀ σ ∈ J, F (σ * τ, 1) = F (σ, 1)) (F1 : F 1 = n) (Θ1 : Θ 1 = 1)
    (hΘ : ∀ σ ∈ J, ∀ τ ∈ J, Θ (σ * τ, 1) = Θ (σ, 1) * Θ (τ, 1)) (big : s₀ - 1 < swanIntegral J Θ) : swanIntegral J (F * Θ) = n * swanIntegral J Θ := by
  have anti := hJ.filtration.anti
  have z s (h : ∀ τ ∈ up (WeilGroup.ramificationGroup p) J s, Θ (τ, 1) = 1) : codim J Θ s = 0 := by simp [codim, mean_congr hJ h, Θ1]
  have y s τ (m : τ ∈ up (WeilGroup.ramificationGroup p) J s) (c : Θ (τ, 1) ≠ 1) : codim J Θ s = 1 := by rw [mean_zero hJ m c fun σ n => hΘ σ n τ (up_le m), Θ1, one_re]
  obtain ⟨τ, m, c⟩ : ∃ τ ∈ up (WeilGroup.ramificationGroup p) J s₀, Θ (τ, 1) ≠ 1 := by
    by_contra! h
    have e : swanIntegral J Θ = ∫ s in Ioc 1 s₀, codim J Θ s := setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun s hs => z s fun τ m => h τ (anti (le_of_not_ge fun l => hs.2 ⟨hs.1, l⟩) m)
    suffices ‖∫ s in Ioc 1 s₀, codim J Θ s‖ ≤ 1 * volume.real (Ioc 1 s₀) by
      rw [← e, Real.volume_real_Ioc_of_le s1] at this
      linarith [Real.le_norm_self (swanIntegral J Θ)]
    refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun s _ => ?_
    by_cases h : ∀ τ ∈ up (WeilGroup.ramificationGroup p) J s, Θ (τ, 1) = 1
    · simp [z s h]
    · push Not at h
      obtain ⟨τ, m, c⟩ := h
      simp [y s τ m c]
  rw [swanIntegral, swanIntegral, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  rcases le_total s s₀ with l | l
  · simp [y s τ (anti l m) c, F1, Θ1,
      mean_zero hJ (G := F * Θ) (anti l m) c fun σ n => by simp [hΘ σ n τ (up_le m), hF τ m σ n, mul_assoc]]
  · have e := mean_congr hJ (s := s) (f := fun σ => (F * Θ) (σ, 1)) (g := fun σ => n * Θ (σ, 1)) fun σ m => by
      rw [← F1, Pi.mul_apply, ← one_mul σ, hF σ (anti l m) 1 J.one_mem]; rfl
    simp only [codim, e, integral_const_mul]
    simp [F1, Θ1, mul_sub]

end GeneralLinearForms.EpsilonFactors₂.Equal
