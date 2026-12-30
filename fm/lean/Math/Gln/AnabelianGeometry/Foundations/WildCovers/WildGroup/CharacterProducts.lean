import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.Characters

namespace PadicSections
namespace Y

section Y7W
variable {P M : Type} [Group P] [CommGroup M] {d : ℕ}

theorem characterPowerProduct_add (κ : Fin d → P →* M) (n n' : Fin d → ℤ) (σ : P) :
    CharacterPowerProduct κ (n + n') σ = CharacterPowerProduct κ n σ * CharacterPowerProduct κ n' σ := by
  unfold CharacterPowerProduct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [zpow_add]

theorem characterPowerProduct_sub (κ : Fin d → P →* M) (n n' : Fin d → ℤ) (σ : P) :
    CharacterPowerProduct κ (n - n') σ = CharacterPowerProduct κ n σ * (CharacterPowerProduct κ n' σ)⁻¹ := by
  unfold CharacterPowerProduct
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [zpow_sub]

theorem characterPowerProduct_single (κ : Fin d → P →* M) (i : Fin d) (c : ℤ) (σ : P) :
    CharacterPowerProduct κ (c • Pi.single i 1) σ = κ i σ ^ c := by
  unfold CharacterPowerProduct
  rw [Finset.prod_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem sum_smul_pi_single_one (i : Fin d) (c : ℤ) :
    ∑ x, (c • Pi.single i (1 : ℤ)) x = c := by
  simp [Pi.single_apply]

theorem card_exponentSupport_le (n : Fin d → ℤ) (s : Finset (Fin d)) (h : ∀ x, x ∉ s → n x = 0) :
    (ExponentSupport n).card ≤ s.card := by
  apply Finset.card_le_card
  intro x hx
  by_contra hxs
  simp [ExponentSupport, h x hxs] at hx

end Y7W

theorem secondCharacterConditionOfNontrivial_holds : SecondCharacterConditionOfNontrivial := by
  intro P M _ _ d q m κ hq hm hW j hj i i' hii'
  have : NeZero (q ^ m) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hnd : ¬ (q : ℤ) ∣ (j.val : ℤ) := by
    intro h
    rw [Int.natCast_dvd_natCast] at h
    obtain ⟨c, hc⟩ := h
    have hj' : j = ((q : ℕ) : ZMod (q ^ m)) * ((c : ℕ) : ZMod (q ^ m)) := by
      rw [← ZMod.natCast_zmod_val j, hc]
      push_cast
      ring
    rw [hj'] at hj
    have hu : IsUnit ((q : ℕ) : ZMod (q ^ m)) := isUnit_of_mul_isUnit_left hj
    rw [ZMod.isUnit_iff_coprime] at hu
    have hqq : Nat.Coprime q q := Nat.Coprime.coprime_dvd_right (dvd_pow_self q (by omega)) hu
    rw [Nat.coprime_self] at hqq
    exact hq.one_lt.ne' hqq
  set n : Fin d → ℤ := (j.val : ℤ) • Pi.single i 1 - (j.val : ℤ) • Pi.single i' 1 with hn
  have hsupp : (ExponentSupport n).card ≤ 4 := by
    refine (card_exponentSupport_le n {i, i'} ?_).trans (Finset.card_le_two.trans (by norm_num))
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [hn, hx.1, hx.2]
  have hprim : ∃ x, ¬ (q : ℤ) ∣ n x := ⟨i, by
    simp only [hn, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hii',
      smul_eq_mul, mul_one, mul_zero, sub_zero]
    exact hnd⟩
  obtain ⟨σ, hσ⟩ := hW n hsupp hprim
  refine ⟨σ, fun h => hσ ?_⟩
  rw [hn, characterPowerProduct_sub, characterPowerProduct_single, characterPowerProduct_single, zpow_natCast, zpow_natCast, h,
    mul_inv_cancel]

theorem firstCharacterConditionOfNontrivial_holds : FirstCharacterConditionOfNontrivial := by
  intro P M _ _ d q κ hW i j hj ik jk hsum
  set n : Fin d → ℤ := j • Pi.single i 1 - (jk 0 • Pi.single (ik 0) 1 +
    jk 1 • Pi.single (ik 1) 1 + jk 2 • Pi.single (ik 2) 1) with hn
  have hsupp : (ExponentSupport n).card ≤ 4 := by
    refine (card_exponentSupport_le n {i, ik 0, ik 1, ik 2} ?_).trans Finset.card_le_four
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [hn, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
  have hprim : ∃ x, ¬ (q : ℤ) ∣ n x := by
    by_contra hall
    push Not at hall
    have hs : (q : ℤ) ∣ ∑ x, n x := Finset.dvd_sum fun x _ => hall x
    have hval : ∑ x, n x = j - ∑ k, jk k := by
      rw [hn]
      simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        sum_smul_pi_single_one, Fin.sum_univ_three]
    rw [hval] at hs
    exact hj (by simpa using dvd_add hs hsum)
  obtain ⟨σ, hσ⟩ := hW n hsupp hprim
  refine ⟨σ, fun h => hσ ?_⟩
  rw [hn, characterPowerProduct_sub, characterPowerProduct_add, characterPowerProduct_add, characterPowerProduct_single, characterPowerProduct_single,
    characterPowerProduct_single, characterPowerProduct_single, h, Fin.prod_univ_three, mul_inv_cancel]

end Y
end PadicSections
