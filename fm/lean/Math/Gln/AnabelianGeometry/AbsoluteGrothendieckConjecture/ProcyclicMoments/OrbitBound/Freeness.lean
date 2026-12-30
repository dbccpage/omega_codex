import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.OrderOneBoundStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.HeisenbergFreeness.Main

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.P1
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ScaledProcyclicMoments.HeisenbergFreeness Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem p1_small {h : ℕ} {A : Matrix (Fin h) (Fin h) ℤ_[p]} (hA : IsUnit A.det)
    (d : Fin h → ℤ_[p]) (hd : ∀ i, ‖(A *ᵥ d) i‖ ≤ (p : ℝ) ^ (-1 : ℤ)) :
    ∀ j, ‖d j‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
  have hr : (0 : ℝ) ≤ (p : ℝ) ^ (-1 : ℤ) :=
    (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).le
  have hdd : d = A⁻¹ *ᵥ (A *ᵥ d) := by
    rw [mulVec_mulVec, nonsing_inv_mul A hA, one_mulVec]
  intro j
  rw [hdd]
  refine padicInt_norm_sum_le p _ _ hr fun i _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hd i)

theorem p1_unit {a : ℤ_[p]} (ha : ‖a - 1‖ ≤ (p : ℝ) ^ (-1 : ℤ)) : IsUnit a := by
  by_contra hn
  rw [PadicInt.not_isUnit_iff] at hn
  have hp1 : (p : ℝ) ^ (-1 : ℤ) < 1 := by
    apply zpow_lt_one_of_neg₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by norm_num)
  have h1 := PadicInt.nonarchimedean a (-(a - 1))
  rw [norm_neg, show a + -(a - 1) = 1 by ring, norm_one] at h1
  have := lt_of_le_of_lt h1 (max_lt hn (lt_of_le_of_lt ha hp1))
  exact lt_irrefl _ this

theorem p1_free : AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent.FreenessStep p := by
  intro F _ _ _ V Vk h π Ω A l' i₀ k z x g hVo hAb hC hΩ hT hk hz hA hAz hAz' hl' hVk hx hx1 hg
    hfix
  have hxV : x ∈ V := ((hVk x).1 hx).1
  have hr1 : ∀ {a : ℤ_[p]}, PadicInt.toZModPow k a = 0 → ‖a‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    intro a ha
    rw [toZModPow_eq_zero_iff_norm_le] at ha
    refine ha.trans (zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) ?_)
    simp only [neg_le_neg_iff]
    exact_mod_cast hk
  set v : Fin h → ℤ_[p] := fun j => π j x with hv
  set w : Fin h → ℤ_[p] := fun j => π j z with hw
  have hd : ∀ j, ‖(v - w) j‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    apply p1_small p hA
    intro i
    rw [mulVec_sub, Pi.sub_apply]
    by_cases hi : i = i₀
    · subst hi
      have h1 : (A *ᵥ w) i = 1 := hAz
      rw [h1]
      have h2 : ‖A i ⬝ᵥ v - 1‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
        rw [PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
        simpa using hx1
      exact h2
    · have h1 : (A *ᵥ w) i = 0 := hAz' i hi
      rw [h1, sub_zero]
      exact hr1 (((hVk x).1 hx).2 i hi)
  refine (hVk g).2 ⟨hg, fun i hi => ?_⟩
  set la : F → ℤ_[p] := fun y => ∑ j, A i j * π j y with hla
  set l : F → ℤ_[p] := fun y => ∑ j, l' i j * π j y with hl
  have hlaH : IsHom p V la := isHom_comb p π hC.1 (A i)
  have hlH : IsHom p V l := isHom_comb p π hC.1 (l' i)
  have horth : A i ⬝ᵥ Ω *ᵥ l' i = 0 := by
    rcases hΩ with h0 | ⟨-, hΩt, -⟩
    · rw [h0, zero_mulVec, dotProduct_zero]
    · rw [dotProduct_mulVec, ← mulVec_transpose, hΩt, neg_mulVec, neg_dotProduct, dotProduct_comm,
        (hl' i hi).2, neg_zero]
  have hTn : ∀ n : ℕ, ∃ T : F → ZMod (p ^ n), IsLocallyConstant (fun y : V => T y) ∧
      ∀ y ∈ V, ∀ z ∈ V, T (y * z) = T y + T z + PadicInt.toZModPow n (la y * l z) :=
    fun n => hT (A i) (l' i) horth n
  have hlx : IsUnit (l x) := by
    apply p1_unit p
    have h1 : l x - 1 = ∑ j, l' i j * (v - w) j := by
      have h2 : l' i ⬝ᵥ w = 1 := (hl' i hi).1
      simp only [dotProduct] at h2
      simp only [hl, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hv, h2]
    rw [h1]
    refine padicInt_norm_sum_le p _ _ (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).le
      fun j _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hd j)
  have hVi : ∀ y, y ∈ frKer p hlaH k ↔ y ∈ V ∧ PadicInt.toZModPow k (la y) = 0 :=
    fun y => Iff.rfl
  have hkVi : Vk ≤ frKer p hlaH k := fun y hy => ⟨((hVk y).1 hy).1, ((hVk y).1 hy).2 i hi⟩
  by_contra hgi
  obtain ⟨mu, hmu, hndvd⟩ := fr_main p F V (frKer p hlaH k) la l k x g hVo hAb hlaH hlH hTn hVi
    (hkVi hx) hlx hg (fun hgK => hgi hgK.2)
  exact hndvd (hfix mu (fr_isHom_mono p hmu hkVi))

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.P1
