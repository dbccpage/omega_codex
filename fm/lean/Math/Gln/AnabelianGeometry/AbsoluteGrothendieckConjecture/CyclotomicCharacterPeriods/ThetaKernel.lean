import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.SuccessiveApproximation

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.T1 Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

theorem xi_nonZeroDivisor (hB : cyclotomicWittMapValues p k) (hD : cyclotomicWittAdicComplete p k) (α : TiltIntegers p) (a : cyclotomicWittRing p k)
    (hα : α ≠ 0) (h : cyclotomicWittXi k α * a = 0) : a = 0 := by
  have hinj := injective_of_reduction_injective hD (AddMonoidHom.mulLeft (cyclotomicWittXi k α))
    (fun b => by
      show cyclotomicWittXi k α * (cyclotomicWittRootSubOne p k * b) = cyclotomicWittRootSubOne p k * (cyclotomicWittXi k α * b); ring)
    (fun b hb => by
      change cyclotomicWittReduction p k (cyclotomicWittXi k α * b) = 0 at hb
      rw [map_mul, cyclotomicWittReduction_xi hB] at hb
      exact (mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ hα))
  exact hinj (show cyclotomicWittXi k α * a = cyclotomicWittXi k α * 0 by rw [h, mul_zero])

theorem cyclotomicWittTheta_rootSubOne (hB : cyclotomicWittMapValues p k) (η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1))) :
    cyclotomicWittTheta k η hη (cyclotomicWittRootSubOne p k) = η - 1 := by
  rw [cyclotomicWittRootSubOne_eq, map_sub, hB.th_z, map_one]

theorem exists_eq_xi_mul_of_theta_eq_zero (hB : cyclotomicWittMapValues p k) (hD : cyclotomicWittAdicComplete p k) (η : ℂ_[p])
    (hη : IsPrimitiveRoot η (p ^ (k + 1))) (α : TiltIntegers p) (hα : untiltHom p α ^ (p - 1) = η - 1)
    (a : cyclotomicWittRing p k) (ha : cyclotomicWittTheta k η hη a = 0) : ∃ b : cyclotomicWittRing p k, a = cyclotomicWittXi k α * b := by
  obtain ⟨hne, -, -⟩ := hB.pi_norm η η hη hη
  have hth_xi : cyclotomicWittTheta k η hη (cyclotomicWittXi k α) = 0 := by
    rw [cyclotomicWittXi, map_sub, hB.theta_teichmuller₂, map_pow, hα, cyclotomicWittTheta_rootSubOne hB, sub_self]
  have hϖ : α ^ (p - 1) ≠ 0 := fun h => hne (by rw [← hα, ← map_pow, h, untiltHom_zero])
  refine exists_eq_of_successive_approximation hD (AddMonoidHom.mulLeft (cyclotomicWittXi k α))
    (fun b => by
      show cyclotomicWittXi k α * (cyclotomicWittRootSubOne p k * b) = cyclotomicWittRootSubOne p k * (cyclotomicWittXi k α * b); ring)
    (fun a => cyclotomicWittTheta k η hη a = 0) (fun a ha => ?_) a ha
  obtain ⟨a', ha'⟩ := exists_eq_teichmuller_reduction_add_rootSubOne_mul hB hD a
  have hs : untiltHom p (cyclotomicWittReduction p k a) = -((η - 1) * cyclotomicWittTheta k η hη a') := by
    have h := congrArg (cyclotomicWittTheta k η hη) ha'
    rw [ha, map_add, hB.theta_teichmuller₂, map_mul, cyclotomicWittTheta_rootSubOne hB] at h
    linear_combination -h
  have hn : ‖untiltHom p (cyclotomicWittReduction p k a)‖ ≤ ‖untiltHom p (α ^ (p - 1))‖ := by
    rw [hs, norm_neg, norm_mul, map_pow, hα]
    exact mul_le_of_le_one_right (norm_nonneg _) (hB.th_le _ _ _)
  rw [untiltHom_apply, untiltHom_apply] at hn
  obtain ⟨x, hx⟩ := preTilt_dvd_of_norm_untilt_le₂ hϖ hn
  obtain ⟨c, hc⟩ := hD.ker (a - cyclotomicWittXi k α * cyclotomicWittTeichmuller p k x)
    (by rw [map_sub, map_mul, cyclotomicWittReduction_xi hB, hB.reduction_teichmuller₃, hx, sub_self])
  refine ⟨cyclotomicWittTeichmuller p k x, c, sub_eq_iff_eq_add'.mp hc, ?_⟩
  have h := congrArg (cyclotomicWittTheta k η hη) hc
  rw [map_sub, map_mul, map_mul, ha, hth_xi, cyclotomicWittTheta_rootSubOne hB] at h
  exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hne

theorem exists_action_xi_eq_xi_mul (hB : cyclotomicWittMapValues p k) (hD : cyclotomicWittAdicComplete p k) (η : ℂ_[p])
    (hη : IsPrimitiveRoot η (p ^ (k + 1))) (α : TiltIntegers p) (hα : untiltHom p α ^ (p - 1) = η - 1)
    (σ : padicInertiaSubgroup p) (hσ : σ • η = η) : ∃ a : cyclotomicWittRing p k,
    cyclotomicWittAction p k σ (cyclotomicWittXi k α) = cyclotomicWittXi k α * (1 + cyclotomicWittTeichmuller p k (α ^ (p - 1)) * a) := by
  obtain ⟨hne, -, -⟩ := hB.pi_norm η η hη hη
  have hϖ : α ^ (p - 1) ≠ 0 := fun h => hne (by rw [← hα, ← map_pow, h, untiltHom_zero])
  have hs : untiltHom p (σ • α ^ (p - 1)) = untiltHom p (α ^ (p - 1)) := by
    rw [untiltHom_smul, map_pow, hα, ← galoisRingEquivCp_apply, map_sub, map_one, galoisRingEquivCp_apply, hσ]
  have hn : ‖((σ • α ^ (p - 1)).untilt : ℂ_[p])‖ ≤ ‖((α ^ (p - 1)).untilt : ℂ_[p])‖ := by
    rw [← untiltHom_apply, ← untiltHom_apply, hs]
  obtain ⟨e, he⟩ := preTilt_dvd_of_norm_untilt_le₂ hϖ hn
  have h0 : untiltHom p (α ^ (p - 1)) ≠ 0 := by rw [map_pow, hα]; exact hne
  have he1 : untiltHom p e = 1 := by
    refine mul_left_cancel₀ h0 ?_
    rw [mul_one, ← map_mul, ← he, hs]
  obtain ⟨c, hc⟩ := exists_eq_xi_mul_of_theta_eq_zero hB hD η hη α hα (cyclotomicWittTeichmuller p k e - 1)
    (by rw [map_sub, hB.theta_teichmuller₂, map_one, he1, sub_self])
  refine ⟨c, ?_⟩
  have h1 : cyclotomicWittAction p k σ (cyclotomicWittXi k α) =
      cyclotomicWittXi k α + cyclotomicWittTeichmuller p k (α ^ (p - 1)) * (cyclotomicWittTeichmuller p k e - 1) := by
    rw [cyclotomicWittXi, map_sub, hB.actTeichmuller, he, map_mul, cyclotomicWittRootSubOne_eq, map_sub, hB.act_z, map_one]
    ring
  rw [h1, hc]
  ring

theorem thetaKernelPrincipal_of_adicComplete (hB : cyclotomicWittMapValues p k) (hD : cyclotomicWittAdicComplete p k) : thetaKernelPrincipal p k where
  nzd := fun α a hα h => xi_nonZeroDivisor hB hD α a hα h
  ker := fun η hη α hα a ha => exists_eq_xi_mul_of_theta_eq_zero hB hD η hη α hα a ha
  act := fun η hη α hα σ hσ => exists_action_xi_eq_xi_mul hB hD η hη α hα σ hσ

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
