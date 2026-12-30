import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.Characters

namespace PadicSections
namespace Y

lemma padicComplex_norm_prime_eq_inv (q : ℕ) [Fact q.Prime] : ‖(q : ℂ_[q])‖ = (q : ℝ)⁻¹ := by
  have h := PadicComplex.norm_extends' q (q : ℚ_[q])
  rw [Padic.norm_p] at h
  rw [← h]
  congr 1
  exact (map_natCast (algebraMap ℚ_[q] ℂ_[q]) q).symm

theorem kummer_character_order_lower_bound : KummerCharacterOrderLowerBound := by
  intro P M _ _ q _ d κ x B c s hC hK hsB i
  by_contra hne
  simp only [not_exists, ne_eq, not_not] at hne
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq0 : (0 : ℝ) < q := by linarith
  have hK1 := hK (Pi.single i ((q : ℤ) ^ s)) (by
    intro σ
    unfold CharacterPowerProduct
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp only [Pi.single_eq_same]
    have : ((q : ℤ) ^ s) = ((q ^ s : ℕ) : ℤ) := by push_cast; rfl
    rw [this, zpow_natCast]
    exact hne σ)
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
    (fun h => absurd (Finset.mem_univ i) h)] at hK1
  simp only [Pi.single_eq_same, norm_mul, Int.cast_pow, Int.cast_natCast, norm_pow,
    padicComplex_norm_prime_eq_inv] at hK1
  have hC1 := hC (Pi.single i 1) (by
    refine le_trans (Finset.card_le_card (t := {i}) ?_) (by simp)
    intro j hj
    simp only [ExponentSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hji
    exact hj (by simp [Finset.mem_singleton.not.mp hji]))
    ⟨i, by
      simp only [Pi.single_eq_same]
      intro h
      have h1 := Int.eq_one_of_dvd_one (by positivity) h
      have : q = 1 := by exact_mod_cast h1
      exact (Fact.out : q.Prime).one_lt.ne' this⟩
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
    (fun h => absurd (Finset.mem_univ i) h)] at hC1
  simp only [Pi.single_eq_same, Int.cast_one, one_mul] at hC1
  have hpow : ((q : ℝ)⁻¹) ^ s = (q : ℝ) ^ (-(s : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hpow] at hK1
  have hlt : (q : ℝ) ^ (-(s : ℤ)) * (q : ℝ) ^ (-c) < (q : ℝ) ^ (-(s : ℤ)) * ‖x i‖ :=
    mul_lt_mul_of_pos_left hC1 (zpow_pos hq0 _)
  have hle : (q : ℝ) ^ (-B) ≤ (q : ℝ) ^ (-(s : ℤ)) * (q : ℝ) ^ (-c) := by
    rw [← zpow_add₀ hq0.ne']
    exact zpow_le_zpow_right₀ hq1.le (by linarith)
  linarith

end Y
end PadicSections
