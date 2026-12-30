import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.Orthogonality
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Tilt Polynomial
open ArtinGaloisProofs.CyclotomicTiltDivisibility (ZetaFlatScaledPower zetaFlatScaledPower_add sigmaF_Zc_eq_Zc_chi_mul tiltNorm_zetaFlatScaledPower_sub_one z0)
namespace ArtinGaloisProofs.CyclotomicTiltInjectivity
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {z : Fl p}

theorem Zc_natCast_mul_eq_pow (u : ℤ_[p]) (k : ℕ) (a : ℚ_[p]) : ZetaFlatScaledPower u (k * a) = ZetaFlatScaledPower u a ^ k := by
  unfold ZetaFlatScaledPower
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]; congr 1; ring

theorem padic_natCast_p_ne_zero : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero

theorem t_eq {u : ℤ_[p]} (hzu : z = zetaFlat z0 (u : ℚ_[p])) (J : ℕ) : zr z J = ZetaFlatScaledPower u (((p : ℚ_[p]) ^ J)⁻¹) := by
  rw [ArtinGaloisProofs.CyclotomicTiltDivisibility.zetaRoot_eq_root]
  have e : z = ZetaFlatScaledPower u (((p : ℚ_[p]) ^ J)⁻¹) ^ p ^ J := by
    rw [← Zc_natCast_mul_eq_pow, hzu, ArtinGaloisProofs.CyclotomicTiltDivisibility.zetaFlat_Zc_one]; congr 1; push_cast
    exact (mul_inv_cancel₀ (pow_ne_zero _ (padic_natCast_p_ne_zero (p := p)))).symm
  rw [e, tiltRoot_apply_pow]

theorem t_pow {u : ℤ_[p]} (hzu : z = zetaFlat z0 (u : ℚ_[p])) (J e : ℕ) :
    zr z J ^ e = ZetaFlatScaledPower u (e * ((p : ℚ_[p]) ^ J)⁻¹) := by rw [t_eq hzu, Zc_natCast_mul_eq_pow]

theorem zr_pow_eq_zr_pow_mul_of_le {u : ℤ_[p]} (hzu : z = zetaFlat z0 (u : ℚ_[p])) {j J : ℕ} (hj : j ≤ J) (e : ℕ) :
    zr z j ^ e = zr z J ^ (e * p ^ (J - j)) := by
  rw [t_pow hzu, t_pow hzu]; congr 1
  have hJ : (p : ℚ_[p]) ^ J = (p : ℚ_[p]) ^ j * (p : ℚ_[p]) ^ (J - j) := by rw [← pow_add]; congr 1; omega
  rw [hJ]; push_cast
  field_simp [pow_ne_zero _ padic_natCast_p_ne_zero]

theorem σF_t {u : ℤ_[p]} (hzu : z = zetaFlat z0 (u : ℚ_[p])) (g : Γ p) (J e σe : ℕ) (y : ℤ_[p])
    (h : chi g * e = σe + (p : ℤ_[p]) ^ J * y) : σF g (zr z J ^ e) = zr z J ^ σe * ZetaFlatScaledPower u y := by
  rw [t_pow hzu, sigmaF_Zc_eq_Zc_chi_mul, t_pow hzu, ← zetaFlatScaledPower_add]; congr 1
  have h' := congrArg ((↑) : ℤ_[p] → ℚ_[p]) h
  push_cast at h'
  have hP : ((p : ℚ_[p]) ^ J) ≠ 0 := pow_ne_zero _ padic_natCast_p_ne_zero
  field_simp
  linear_combination h'

theorem inClosureIntPolynomials_zetaPower (hz : IsZeta z) {u : ℤ_[p]} (hu : ‖u‖ = 1) (hzu : z = zetaFlat z0 (u : ℚ_[p])) (y : ℤ_[p]) : InClosureIntPolynomials z (ZetaFlatScaledPower u y) := by
  intro N
  set A := y.appr N
  have hA := PadicInt.appr_spec N y
  rw [← PadicInt.norm_le_pow_iff_mem_span_pow] at hA
  refine ⟨(X + 1) ^ A, ?_⟩
  have e1 : aeval (piT z) ((X + 1) ^ A : ℤ[X]) = ZetaFlatScaledPower u ((A : ℕ) : ℚ_[p]) := by
    rw [show ((A : ℕ) : ℚ_[p]) = (A : ℕ) * 1 by ring, Zc_natCast_mul_eq_pow, ← ArtinGaloisProofs.CyclotomicTiltDivisibility.zetaFlat_Zc_one, ← hzu, piT]; simp
  have e2 : ZetaFlatScaledPower u (y : ℚ_[p]) = ZetaFlatScaledPower u ((A : ℕ) : ℚ_[p]) * ZetaFlatScaledPower u ((y : ℚ_[p]) - (A : ℕ)) := by
    rw [← zetaFlatScaledPower_add]; congr 1; ring
  rw [e1, e2, show ZetaFlatScaledPower u ((A : ℕ) : ℚ_[p]) * ZetaFlatScaledPower u ((y : ℚ_[p]) - (A : ℕ)) - ZetaFlatScaledPower u ((A : ℕ) : ℚ_[p]) =
    ZetaFlatScaledPower u ((A : ℕ) : ℚ_[p]) * (ZetaFlatScaledPower u ((y : ℚ_[p]) - (A : ℕ)) - 1) by ring]
  refine dvd_mul_of_dvd_right ?_ _
  by_cases hb : (y : ℚ_[p]) - (A : ℕ) = 0
  · rw [hb]; simp [ZetaFlatScaledPower]
  rw [tilt_dvd_iff_nF_le, tiltNorm_pow₃, ArtinGaloisProofs.CyclotomicTiltDivisibility.tiltNorm_pi_eq_rho hz, tiltNorm_zetaFlatScaledPower_sub_one u hu hb]
  · have hn : ‖(y : ℚ_[p]) - (A : ℕ)‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
      rw [show (y : ℚ_[p]) - (A : ℕ) = ((y - (A : ℕ) : ℤ_[p]) : ℚ_[p]) by push_cast; ring,
        PadicInt.padic_norm_e_of_padicInt]; exact hA
    have hpos : 0 < ‖(y : ℚ_[p]) - (A : ℕ)‖ := norm_pos_iff.2 hb
    have hinv : (N : ℝ) ≤ ‖(y : ℚ_[p]) - (A : ℕ)‖⁻¹ := by
      have h1 : (p : ℝ) ^ (N : ℤ) ≤ ‖(y : ℚ_[p]) - (A : ℕ)‖⁻¹ := by
        rw [le_inv_comm₀ (by have := hp.out.pos; positivity) hpos, ← zpow_neg]; exact hn
      refine le_trans ?_ h1
      rw [zpow_natCast]; exact_mod_cast (Nat.lt_pow_self hp.out.one_lt).le
    calc rho p ^ ‖(y : ℚ_[p]) - (A : ℕ)‖⁻¹ ≤ rho p ^ (N : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge rho_pos rho_lt.le hinv
      _ = rho p ^ N := Real.rpow_natCast _ _

end
end ArtinGaloisProofs.CyclotomicTiltInjectivity
