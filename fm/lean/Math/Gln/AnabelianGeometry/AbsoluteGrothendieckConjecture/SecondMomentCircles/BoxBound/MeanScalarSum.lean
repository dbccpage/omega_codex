import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.BoxBound.MeanInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.PrincipalUnits

namespace AbsoluteGrothendieck.SecondMomentDistributions.BoxBound
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
open Classical

variable {p : ℕ} [Fact p.Prime]

theorem lb_mem_pow {a : ℤ_[p]} {m : ℕ} (h : ‖a‖ ≤ InvPrimePow₂ p m) : ∃ r : ℤ_[p], a = r * (p : ℤ_[p]) ^ m := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 h)
  exact ⟨r, hr.symm⟩

theorem lb_e_congr {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) {a a' : ℤ_[p]} {w : ℚ_[p]} (m : ℕ)
    (ha : ‖a - a'‖ ≤ InvPrimePow₂ p m) (hw : ‖(p : ℚ_[p]) ^ m * w‖ ≤ 1) :
    e ((a : ℚ_[p]) * w) = e ((a' : ℚ_[p]) * w) := by
  obtain ⟨r, hr⟩ := lb_mem_pow ha
  have e1 : (a : ℚ_[p]) * w = (a' : ℚ_[p]) * w + (r : ℚ_[p]) * ((p : ℚ_[p]) ^ m * w) := by
    have : (a : ℚ_[p]) = (a' : ℚ_[p]) + (r : ℚ_[p]) * (p : ℚ_[p]) ^ m := by
      have h2 : a = a' + r * (p : ℤ_[p]) ^ m := by rw [← hr]; ring
      rw [h2]; push_cast; ring
    rw [this]; ring
  rw [e1]
  refine lb_e_add_int he _ _ ?_
  rw [norm_mul, ← PadicInt.norm_def]
  exact mul_le_one₀ (PadicInt.norm_le_one r) (norm_nonneg _) hw

theorem lb_lin_sum {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) (hD1 : AddCharIntegerKernelFacts p) (w : ℚ_[p]) (N m : ℕ)
    (hNm : N ≤ m) (hw : ‖(p : ℚ_[p]) ^ m * w‖ ≤ 1) :
    ∑ j ∈ Finset.range (p ^ (m - N)), e ((1 + (p : ℚ_[p]) ^ N * (j : ℚ_[p])) * w) =
      e w * (if ‖(p : ℚ_[p]) ^ N * w‖ ≤ 1 then ((p ^ (m - N) : ℕ) : ℂ_[p]) else 0) := by
  have hs := (hD1 e he).2.2.2.2 (m - N) ((p : ℚ_[p]) ^ N * w) (by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hNm]; exact hw)
  rw [← hs, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← he.1]; congr 1; ring

theorem lb_int_eq {a i j : ℕ} (hi : i < p ^ a) (hj : j < p ^ a)
    (h : ‖((i : ℤ_[p]) - j)‖ ≤ InvPrimePow₂ p a) : i = j := by
  have h' : ‖(((i : ℤ) - j : ℤ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(a : ℤ)) := by push_cast; exact h
  have hd := PadicInt.norm_int_le_pow_iff_dvd.1 h'
  have hi' : (i : ℤ) < (p : ℤ) ^ a := by exact_mod_cast hi
  have hj' : (j : ℤ) < (p : ℤ) ^ a := by exact_mod_cast hj
  have h0 := Int.eq_zero_of_abs_lt_dvd hd (by
    rw [abs_lt]; constructor <;> omega)
  omega

theorem lb_tsum {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) (hU3 : PrincipalUnitUniqueExponent p) {ρ : ℤ_[p]} {K m : ℕ}
    (hρ : ‖ρ - 1‖ = InvPrimePow₂ p K) (hK : 2 ≤ K) (hKm : K ≤ m) (w : ℚ_[p])
    (hw : ‖(p : ℚ_[p]) ^ m * w‖ ≤ 1) :
    ∑ t ∈ Finset.range (p ^ (m - K)), e (((ρ ^ t : ℤ_[p]) : ℚ_[p]) * w) =
      ∑ j ∈ Finset.range (p ^ (m - K)), e ((1 + (p : ℚ_[p]) ^ K * (j : ℚ_[p])) * w) := by
  have hc : ∀ j : ℕ, ‖(1 + (p : ℤ_[p]) ^ K * j) - 1‖ ≤ InvPrimePow₂ p K := by
    intro j
    rw [add_sub_cancel_left, PadicInt.norm_le_pow_iff_mem_span_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hs : ∀ j : ℕ, ∃ s : ℕ, s < p ^ (m - K) ∧ ‖ρ ^ s - (1 + (p : ℤ_[p]) ^ K * j)‖ ≤ InvPrimePow₂ p m :=
    fun j => (hU3 ρ K m hρ hK hKm _ (hc j)).exists
  choose s hs1 hs2 using hs
  symm
  refine Finset.sum_nbij s (fun j _ => Finset.mem_range.2 (hs1 j)) ?_ ?_ ?_
  · intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    apply lb_int_eq (a := m - K) hi hj
    have h1 := hs2 i
    have h2 := hs2 j
    rw [hij] at h1
    have e1 : (p : ℤ_[p]) ^ K * ((i : ℤ_[p]) - j) =
        (ρ ^ s j - (1 + (p : ℤ_[p]) ^ K * j)) + -(ρ ^ s j - (1 + (p : ℤ_[p]) ^ K * i)) := by ring
    have h3 : ‖(p : ℤ_[p]) ^ K * ((i : ℤ_[p]) - j)‖ ≤ InvPrimePow₂ p m := by
      rw [e1]
      refine (PadicInt.nonarchimedean _ _).trans (max_le h2 ?_)
      rw [norm_neg]; exact h1
    rw [norm_mul, PadicInt.norm_p_pow] at h3
    have e2 : InvPrimePow₂ p m = (p : ℝ) ^ (-(K : ℤ)) * InvPrimePow₂ p (m - K) := by
      simp only [InvPrimePow₂]; rw [← zpow_add₀ lb_p_pos.ne']; congr 1; push_cast [hKm]; ring
    rw [e2] at h3
    exact le_of_mul_le_mul_left h3 (zpow_pos lb_p_pos _)
  · intro t ht
    simp only [Finset.coe_range, Set.mem_Iio] at ht
    have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range (p ^ (m - K)))
      (t := Finset.range (p ^ (m - K))) (fun j _ => s j) (fun j _ => Finset.mem_range.2 (hs1 j))
      (by
        intro i j hi hj hij
        apply lb_int_eq (a := m - K) (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)
        have h1 := hs2 i
        have h2 := hs2 j
        rw [hij] at h1
        have e1 : (p : ℤ_[p]) ^ K * ((i : ℤ_[p]) - j) =
            (ρ ^ s j - (1 + (p : ℤ_[p]) ^ K * j)) + -(ρ ^ s j - (1 + (p : ℤ_[p]) ^ K * i)) := by ring
        have h3 : ‖(p : ℤ_[p]) ^ K * ((i : ℤ_[p]) - j)‖ ≤ InvPrimePow₂ p m := by
          rw [e1]
          refine (PadicInt.nonarchimedean _ _).trans (max_le h2 ?_)
          rw [norm_neg]; exact h1
        rw [norm_mul, PadicInt.norm_p_pow] at h3
        have e2 : InvPrimePow₂ p m = (p : ℝ) ^ (-(K : ℤ)) * InvPrimePow₂ p (m - K) := by
          simp only [InvPrimePow₂]; rw [← zpow_add₀ lb_p_pos.ne']; congr 1; push_cast [hKm]; ring
        rw [e2] at h3
        exact le_of_mul_le_mul_left h3 (zpow_pos lb_p_pos _))
      le_rfl t (Finset.mem_range.2 ht)
    obtain ⟨j, hj, hjt⟩ := hsurj
    exact ⟨j, by simpa using hj, hjt.symm⟩
  · intro j _
    have := lb_e_congr he (a := ρ ^ s j) (a' := 1 + (p : ℤ_[p]) ^ K * j) (w := w) m (hs2 j) hw
    rw [this]; push_cast; rfl

end
end AbsoluteGrothendieck.SecondMomentDistributions.BoxBound
