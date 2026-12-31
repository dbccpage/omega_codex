import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorAction.SurfaceRelator

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open MvPowerSeries
noncomputable section
variable {K : Type} [CommRing K] [IsDomain K] {h : ℕ}

theorem ac_Z (T : Finset (Fin h)) : ∀ f : MvPowerSeries (Fin h) K,
    (∀ μ : Fin h →₀ ℕ, (∀ m ∈ T, μ m = 0) → coeff μ f = 0) →
    ∃ β : Fin h → MvPowerSeries (Fin h) K, f = ∑ m ∈ T, β m * X m := by
  classical
  induction T using Finset.induction_on with
  | empty => exact fun f hf => ⟨0, MvPowerSeries.ext fun μ => by simpa using hf μ (by simp)⟩
  | insert a T ha ih =>
    intro f hf
    let g : MvPowerSeries (Fin h) K := fun m => if m a = 0 then coeff m f else 0
    have hg : ∀ m, coeff m g = if m a = 0 then coeff m f else 0 := fun m => rfl
    obtain ⟨c0, e0⟩ : X a ∣ f - g := by
      rw [X_dvd_iff]; intro m hm; simp [hg, hm]
    obtain ⟨β, hβ⟩ := ih g fun μ hμ => by
      rw [hg]
      split_ifs with h1
      · refine hf μ fun m hm => ?_
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact h1
        · exact hμ m hm
      · rfl
    refine ⟨Function.update β a c0, ?_⟩
    rw [Finset.sum_insert ha, Function.update_self,
      Finset.sum_congr rfl fun m hm => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hm ha)], ← hβ]
    linear_combination e0

theorem sum_smul_eq_zero_of_koszul_relation {M : Type} [AddCommGroup M] [Module (MvPowerSeries (Fin h) K) M] (t : Fin h → M)
    (ht : ∀ i j, (X i : MvPowerSeries (Fin h) K) • t j = (X j : MvPowerSeries (Fin h) K) • t i)
    (T : Finset (Fin h)) : ∀ α : Fin h → MvPowerSeries (Fin h) K, ∑ m ∈ T, α m * X m = 0 →
    ∑ m ∈ T, α m • t m = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    intro α hα
    rw [Finset.sum_insert hj] at hα ⊢
    obtain ⟨β, hβ⟩ := ac_Z T (α j) fun μ hμ => by
      have e : X j * α j = -∑ m ∈ T, α m * X m := by linear_combination hα
      rw [← coeff_add_single_X_mul₂ j, e, map_neg, map_sum, neg_eq_zero]
      refine Finset.sum_eq_zero fun m hm => X_dvd_iff.1 (dvd_mul_left (X m) (α m)) _ ?_
      simp [hμ m hm, Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hm hj)]
    have h1 := ih (fun m => β m * X j + α m) (by
      rw [← hα, hβ, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring)
    rw [← h1, hβ, Finset.sum_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [add_smul, mul_smul, mul_smul, ht]

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
