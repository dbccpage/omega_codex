import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.PrincipalUnitNormalForm.NormalForm

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries AbsoluteGrothendieck.SenFunctionGaussPoints.U

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem a_A : PrincipalUnitNormalForm p := by
  intro K _ _ _ _ _ g ps hpn hps hc1 hgn hNP0
  have hp := (Fact.out : p.Prime)
  have hp0 : 0 < ‖(p : K)‖ := by rw [hpn]; exact inv_pos.mpr (Nat.cast_pos.mpr hp.pos)
  set P : TA K (Fin g) := polyradiusTateAlgebra₂.mk ps hps
  have hPv : P.val = ps := rfl
  have hNP : ∀ y : TA K (Fin g), y ^ p ≠ P := fun y hy =>
    hNP0 y.val y.restricted (by rw [← a_val_pow, hy, hPv])
  have hst0 : a_St p P 1 (P - 1) := by
    refine ⟨by rw [polyradiusTateAlgebra₂.val_one, map_one], by rw [sub_self, norm_zero]; exact one_pos, ?_, ?_,
      by ring⟩
    · rw [polyradiusTateAlgebra₂.val_sub, hPv, polyradiusTateAlgebra₂.val_one, map_sub, hc1, map_one, sub_self]
    · rw [tateAlgebra_norm_eq_gaussNorm, polyradiusTateAlgebra₂.val_sub, hPv, polyradiusTateAlgebra₂.val_one]; exact hgn
  obtain ⟨q, w, hst, hbad⟩ := a_normal p hp0 hNP hst0
  have hwp := norm_prime_pow_le_of_not_pth_power p hp0 hNP hst
  have hwpos := a_pos p hp0 hNP hst
  obtain ⟨hq0, hq1, hw0, hw1, hPq⟩ := hst
  obtain ⟨I0, hI0⟩ := a_attained w
  set c := coeff I0 w.val
  have hc0 : c ≠ 0 := norm_pos_iff.mp (hI0 ▸ hwpos)
  set β := chosenPthRoot p c
  have hβ : β ^ p = c := chosenPthRoot_pow p c
  have hβn : ‖β‖ ^ p = ‖w‖ := by rw [← norm_pow, hβ, hI0]
  refine ⟨q.val, C c⁻¹ * w.val, β, q.restricted, hq0, ?_, ?_, ?_, IsInUnitTateAlgebra.mul (isInUnitTateAlgebra_C _) w.restricted,
    ?_, ?_, ?_, ?_⟩
  · rw [← polyradiusTateAlgebra₂.val_one, ← polyradiusTateAlgebra₂.val_sub, ← tateAlgebra_norm_eq_gaussNorm]; exact hq1
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _) hp.ne_zero).mp ?_
    rw [← pow_mul, mul_comm, pow_mul, hβn]
    exact hwp
  · exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).mp (hβn ▸ hw1)
  · rw [map_mul, hw0, mul_zero]
  · rw [gaussNorm_C_mul, ← tateAlgebra_norm_eq_gaussNorm, norm_inv, ← hI0, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc0)]
  · intro I hI
    set L : Fin g →₀ ℕ := Finsupp.mapRange (fun n => n / p) (Nat.zero_div p) I
    have hL : p • L = I := by
      ext i
      rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply, Nat.mul_div_cancel' (hI i)]
    rw [coeff_C_mul, norm_mul, norm_inv, ← hL, hI0]
    rw [inv_mul_lt_one₀ hwpos]
    exact hbad L
  · have h := congrArg polyradiusTateAlgebra₂.val hPq
    rw [hPv, polyradiusTateAlgebra₂.val_mul, a_val_pow, polyradiusTateAlgebra₂.val_add, polyradiusTateAlgebra₂.val_one] at h
    rw [hβ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
    exact h

end

end AbsoluteGrothendieck.UltrametricPolydiscs
