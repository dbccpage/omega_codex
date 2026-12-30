import Mathlib

namespace AbsoluteGrothendieck.UniformWeights.CorrectedOperator
open MvPowerSeries
variable {σ K : Type} [Field K]

theorem lb_coeff_X_mul (s : σ) (I : σ →₀ ℕ) (g : MvPowerSeries σ K) :
    coeff (Finsupp.single s 1 + I) (X s * g) = coeff I g := by
  rw [X_def, coeff_add_monomial_mul, one_mul]

theorem lb_X_ne (s : σ) : (X s : MvPowerSeries σ K) ≠ 0 := by
  intro h
  have := lb_coeff_X_mul (K := K) s 0 1
  rw [h] at this
  simp at this

theorem lb_coeff_zero (s : σ) (I : σ →₀ ℕ) (hI : I s = 0) (g : MvPowerSeries σ K) : coeff I (X s * g) = 0 :=
  X_dvd_iff.mp (dvd_mul_right _ _) I hI

theorem lb_span (T : Finset σ) : ∀ g : MvPowerSeries σ K, (∀ I : σ →₀ ℕ, (∀ i ∈ T, I i = 0) → coeff I g = 0) →
    ∃ q : σ → MvPowerSeries σ K, g = ∑ i ∈ T, q i * X i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact fun g hg => ⟨0, by ext I; simpa using hg I (by simp)⟩
  | insert s T hs ih =>
    intro g hg
    let r : MvPowerSeries σ K := fun I => if I s = 0 then coeff I g else 0
    have hr : ∀ I, coeff I r = if I s = 0 then coeff I g else 0 := fun _ => rfl
    obtain ⟨a, ha⟩ : (X s : MvPowerSeries σ K) ∣ g - r :=
      X_dvd_iff.mpr fun I hI => by rw [map_sub, hr, if_pos hI, sub_self]
    obtain ⟨q, hq⟩ := ih r fun I hI => by
      rw [hr]
      split_ifs with h
      · exact hg I fun i hi => by
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact h
          · exact hI i hi
      · rfl
    refine ⟨Function.update q s a, ?_⟩
    have e : ∑ i ∈ T, Function.update q s a i * X i = ∑ i ∈ T, q i * X i :=
      Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hs)]
    rw [Finset.sum_insert hs, Function.update_self, e, ← hq, mul_comm, ← ha]
    ring

theorem exists_eq_X_mul_of_X_mul_eq {s t : σ} (hst : s ≠ t) {g a : MvPowerSeries σ K} (h : X t * g = X s * a) : ∃ b, g = X s * b :=
  X_dvd_iff.mpr fun I hI => by
    rw [← lb_coeff_X_mul t I g, h]
    exact lb_coeff_zero s _ (by simp [hI, hst]) a

theorem exists_eq_X_mul_add_X_mul_of_X_mul_eq {s t u : σ} (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) {g a b : MvPowerSeries σ K}
    (h : X u * g = X s * a + X t * b) : ∃ a' b', g = X s * a' + X t * b' := by
  classical
  obtain ⟨q, hq⟩ := lb_span {s, t} g fun I hI => by
    rw [← lb_coeff_X_mul u I g, h, map_add, lb_coeff_zero s _ (by simp [hI s (by simp), hsu]) a,
      lb_coeff_zero t _ (by simp [hI t (by simp), htu]) b, add_zero]
  exact ⟨q s, q t, by rw [hq, Finset.sum_pair hst]; ring⟩

theorem lb_max [Fintype σ] {g : MvPowerSeries σ K} (hg : constantCoeff g = 0) :
    ∃ q : σ → MvPowerSeries σ K, g = ∑ i, q i * X i :=
  lb_span Finset.univ g fun I hI => by
    have : I = 0 := by ext i; exact hI i (Finset.mem_univ i)
    rw [this, coeff_zero_eq_constantCoeff_apply, hg]

theorem koszul_exact_degree_two₂ {s t u : σ} (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) (c : σ → σ → MvPowerSeries σ K)
    (hc : ∀ i j l, X l * c i j - X j * c i l + X i * c j l = 0) :
    ∃ b : σ → MvPowerSeries σ K, ∀ i l, c i l = X l * b i - X i * b l := by
  obtain ⟨α, β, h⟩ := exists_eq_X_mul_add_X_mul_of_X_mul_eq hst hsu htu (g := c s t) (a := -c t u) (b := c s u)
    (by linear_combination hc s t u)
  have h1 : ∀ l, ∃ b, X l * β - c s l = X s * b := fun l =>
    exists_eq_X_mul_of_X_mul_eq hst (a := -c t l - X l * α) (by linear_combination hc s t l - X l * h)
  choose b hb using h1
  refine ⟨b, fun i l => mul_left_cancel₀ (lb_X_ne s) ?_⟩
  linear_combination hc s i l + X l * hb i - X i * hb l

theorem koszul_exact_degree_one₂ {s t : σ} (hst : s ≠ t) (n : σ → MvPowerSeries σ K) (hn : ∀ i j, X j * n i = X i * n j) :
    ∃ u, ∀ i, n i = X i * u := by
  obtain ⟨u, hu⟩ := exists_eq_X_mul_of_X_mul_eq hst (hn s t)
  refine ⟨u, fun i => mul_left_cancel₀ (lb_X_ne s) ?_⟩
  rw [hn i s, hu]
  ring

end AbsoluteGrothendieck.UniformWeights.CorrectedOperator
