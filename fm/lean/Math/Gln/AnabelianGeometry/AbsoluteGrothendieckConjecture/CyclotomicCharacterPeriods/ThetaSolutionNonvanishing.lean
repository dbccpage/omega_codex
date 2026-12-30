import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.IntermediateStatements

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.T1 Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

theorem frobenius_fixes_cyclotomicWittRootSubOne (hB : cyclotomicWittMapValues p k) : cyclotomicWittFrobenius p k (cyclotomicWittRootSubOne p k) = cyclotomicWittRootSubOne p k := by
  rw [cyclotomicWittRootSubOne, map_sub, map_one, hB.phi_z]

theorem cyclotomicWittAction_rootSubOne (hB : cyclotomicWittMapValues p k) (σ : padicInertiaSubgroup p) :
    cyclotomicWittAction p k σ (cyclotomicWittRootSubOne p k) = cyclotomicWittRootSubOne p k := by
  rw [cyclotomicWittRootSubOne, map_sub, map_one, hB.act_z]

theorem theta_rootSubOne_eq_sub_one (hB : cyclotomicWittMapValues p k) (η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1))) :
    cyclotomicWittTheta k η hη (cyclotomicWittRootSubOne p k) = η - 1 := by
  rw [cyclotomicWittRootSubOne, map_sub, map_one, hB.th_z]

theorem cyclotomicWittTheta_xi (hB : cyclotomicWittMapValues p k) (η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1)))
    (α : TiltIntegers p) : cyclotomicWittTheta k η hη (cyclotomicWittXi k α) = untiltHom p α ^ (p - 1) - (η - 1) := by
  rw [cyclotomicWittXi, map_sub, hB.theta_teichmuller₂, map_pow, theta_rootSubOne_eq_sub_one hB]

theorem theta_ne_zero_of_frobenius_eq_xi_mul (hB : cyclotomicWittMapValues p k) (hD : cyclotomicWittAdicComplete p k) (hS : frobeniusEquationSolutions p k)
    (η₀ η : ℂ_[p]) (hη₀ : IsPrimitiveRoot η₀ (p ^ (k + 1))) (hη : IsPrimitiveRoot η (p ^ (k + 1)))
    (α : TiltIntegers p) (y : cyclotomicWittRing p k) (hα : untiltHom p α ^ (p - 1) = η₀ - 1)
    (hy : cyclotomicWittFrobenius p k y = cyclotomicWittXi k α * y) (hr : cyclotomicWittReduction p k y = α) : cyclotomicWittTheta k η hη y ≠ 0 := by
  obtain ⟨y₁, rfl⟩ := hS.bij.2 y
  have hβα : cyclotomicWittReduction p k y₁ ^ p = α := by rw [← hr, hB.red_phi]
  have hxi : cyclotomicWittFrobenius p k (cyclotomicWittXi k (cyclotomicWittReduction p k y₁)) = cyclotomicWittXi k α := by
    rw [cyclotomicWittXi, cyclotomicWittXi, map_sub, hB.frobenius_teichmuller₈, frobenius_fixes_cyclotomicWittRootSubOne hB, ← hβα, ← pow_mul, ← pow_mul,
      mul_comm]
  have hy₁ : cyclotomicWittFrobenius p k y₁ = cyclotomicWittXi k (cyclotomicWittReduction p k y₁) * y₁ :=
    hS.bij.1 (by rw [map_mul, hxi, hy])
  have hp2 : 2 ≤ p := hp.out.two_le
  obtain ⟨hne0, hlt1, heq⟩ := hB.pi_norm η₀ η hη₀ hη
  set t : ℝ := ‖untiltHom p (cyclotomicWittReduction p k y₁)‖ with ht
  have he : ‖η - 1‖ = t ^ (p * (p - 1)) := by
    rw [heq, ← hα, ← hβα, map_pow, norm_pow, norm_pow, ← pow_mul]
  have he0 : 0 < ‖η₀ - 1‖ := norm_pos_iff.mpr hne0
  have h1 : 1 < p * (p - 1) := by
    have : 1 ≤ p - 1 := by omega
    nlinarith
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne (norm_nonneg _) (fun h => ?_)
    rw [← h, zero_pow (lt_trans zero_lt_one h1).ne', heq] at he
    linarith
  have ht1 : t < 1 := by
    rcases (untiltHom_le (cyclotomicWittReduction p k y₁)).lt_or_eq with h | h
    · exact h
    · have h' : t = 1 := h
      rw [heq, h', one_pow] at he; linarith
  have hlt : ∀ m : ℕ, m < p * (p - 1) → ‖η - 1‖ < t ^ m := fun m hm => by
    rw [he]; exact pow_lt_pow_right_of_lt_one₀ ht0 ht1 hm
  have h2 : p - 1 < p * (p - 1) := by
    have : 1 ≤ p - 1 := by omega
    nlinarith
  rw [hy₁, map_mul]
  apply mul_ne_zero
  · rw [cyclotomicWittTheta_xi hB]
    intro h0
    have h3 := hlt _ h2
    rw [← norm_pow, ← sub_eq_zero.mp h0] at h3
    exact lt_irrefl _ h3
  · obtain ⟨r, hr'⟩ := hD.ker (y₁ - cyclotomicWittTeichmuller p k (cyclotomicWittReduction p k y₁))
      (by rw [map_sub, hB.reduction_teichmuller₃, sub_self])
    rw [sub_eq_iff_eq_add] at hr'
    rw [hr', map_add, hB.theta_teichmuller₂, map_mul, theta_rootSubOne_eq_sub_one hB]
    intro h0
    have h3 := hlt 1 h1
    have h6 : untiltHom p (cyclotomicWittReduction p k y₁) = -((η - 1) * cyclotomicWittTheta k η hη r) := by
      linear_combination h0
    rw [pow_one, ht, h6, norm_neg, norm_mul] at h3
    have h4 := hB.th_le η hη r
    have h5 : ‖η - 1‖ * ‖cyclotomicWittTheta k η hη r‖ ≤ ‖η - 1‖ :=
      mul_le_of_le_one_right (norm_nonneg _) h4
    linarith

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
