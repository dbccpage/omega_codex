import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.CharacterNorm
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.AxSenTateParts
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Tilt
namespace ArtinGaloisProofs.CyclotomicTiltDivisibility
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem tiltNorm_map_pow₂ (x : Fl p) (n : ℕ) : nF (x ^ n) = nF x ^ n := by
  induction n with
  | zero => simp [nF_one']
  | succ n ih => rw [pow_succ, fl1.mul, ih, pow_succ]

theorem tiltNorm_apply_le_one₃ (x : Fl p) : nF x ≤ 1 := (mem_padicComplexInt_iff_norm_le_one₃ _).1 (PreTilt.untilt x).2

theorem dvd_σF {g : Γ p} {a x : Fl p} (h : a ∣ x) : a ∣ σF g x := by
  rw [tilt_dvd_iff_nF_le] at h ⊢; rwa [tiltNorm_galois_eq]

theorem zetaFlat_Zc_one (u : ℤ_[p]) : zetaFlat (z0 (p := p)) (u : ℚ_[p]) = ZetaFlatScaledPower u 1 := by simp [ZetaFlatScaledPower]

theorem tiltNorm_pi_eq_rho {z : Fl p} (hz : IsZeta z) : nF (piT z) = rho p := by
  obtain ⟨u, hu, rfl⟩ := exists_Z hz
  rw [piT, zetaFlat_Zc_one, tiltNorm_zetaFlatScaledPower_sub_one u hu one_ne_zero]; simp

theorem pi_ne_zero {z : Fl p} (hz : IsZeta z) : piT z ≠ 0 := by
  intro h
  have := tiltNorm_pi_eq_rho hz
  rw [h, (fl1.zero 0).2 rfl] at this
  exact (rho_pos (p := p)).ne this

theorem pi_step {z : Fl p} (hz : IsZeta z) {γ : Γ p} {m : ℕ} (hε : EpsNear m γ) :
    piT z ^ p ^ m ∣ σF γ (piT z) - piT z := by
  have hρ := tiltNorm_pi_eq_rho hz
  obtain ⟨u, hu, rfl⟩ := exists_Z hz
  set b : ℚ_[p] := ((chi γ : ℤ_[p]) : ℚ_[p]) - 1 with hb
  have e : σF γ (piT (zetaFlat z0 (u : ℚ_[p]))) - piT (zetaFlat z0 (u : ℚ_[p])) = ZetaFlatScaledPower u 1 * (ZetaFlatScaledPower u b - 1) := by
    have hcb : ((chi γ : ℤ_[p]) : ℚ_[p]) * 1 = 1 + b := by rw [hb]; ring
    rw [piT, zetaFlat_Zc_one, map_sub, map_one, sigmaF_Zc_eq_Zc_chi_mul, hcb, zetaFlatScaledPower_add]; ring
  rw [e]
  by_cases hb0 : b = 0
  · rw [hb0]; simp [ZetaFlatScaledPower]
  have hn : ‖b‖ ≤ (p : ℝ) ^ (-m : ℤ) := by
    have h1 : ((chi γ : ℤ_[p]) - 1) ∈ Ideal.span {(p : ℤ_[p]) ^ m} := hε
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow] at h1
    rw [hb, show ((chi γ : ℤ_[p]) : ℚ_[p]) - 1 = (((chi γ : ℤ_[p]) - 1 : ℤ_[p]) : ℚ_[p]) by push_cast; ring,
      PadicInt.padic_norm_e_of_padicInt]
    exact h1
  have hpos : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have hinv : ((p ^ m : ℕ) : ℝ) ≤ ‖b‖⁻¹ := by
    rw [le_inv_comm₀ (by exact_mod_cast pow_pos hp.out.pos m) hpos]
    refine hn.trans_eq ?_
    simp [zpow_neg, zpow_natCast]
  rw [tilt_dvd_iff_nF_le, fl1.mul, tiltNorm_map_pow₂, hρ, tiltNorm_zetaFlatScaledPower_sub_one u hu hb0]
  calc nF (ZetaFlatScaledPower u 1) * rho p ^ ‖b‖⁻¹ ≤ 1 * rho p ^ ‖b‖⁻¹ :=
        mul_le_mul_of_nonneg_right (tiltNorm_apply_le_one₃ _) (Real.rpow_nonneg rho_pos.le _)
    _ ≤ rho p ^ (((p ^ m : ℕ)) : ℝ) := by
        rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_ge rho_pos rho_lt.le hinv
    _ = rho p ^ p ^ m := by rw [Real.rpow_natCast]

theorem pow_step {z : Fl p} (hz : IsZeta z) {γ : Γ p} {m : ℕ} (hε : EpsNear m γ) (n : ℕ) :
    piT z ^ (n + p ^ m - 1) ∣ σF γ (piT z ^ n) - piT z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : σF γ (piT z ^ (n + 1)) - piT z ^ (n + 1) =
        σF γ (piT z ^ n) * (σF γ (piT z) - piT z) + (σF γ (piT z ^ n) - piT z ^ n) * piT z := by
      rw [map_pow, map_pow, pow_succ, pow_succ]; ring
    rw [e]
    have hpm : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.out.pos
    refine dvd_add ?_ ?_
    · refine (pow_dvd_pow _ (by omega : n + 1 + p ^ m - 1 ≤ n + p ^ m)).trans ?_
      rw [pow_add]; exact mul_dvd_mul (dvd_σF dvd_rfl) (pi_step hz hε)
    · rw [show n + 1 + p ^ m - 1 = (n + p ^ m - 1) + 1 by omega, pow_succ]; exact mul_dvd_mul ih dvd_rfl

theorem natCast_eq_zero_of_pi_dvd {z : Fl p} (hz : IsZeta z) (c : ℕ) (h : piT z ∣ (c : Fl p)) :
    (c : Fl p) = 0 := by
  by_contra h0
  have h1 : (c : ZMod p) ≠ 0 := by
    intro h2; apply h0; rw [← map_natCast (ZMod.castHom (dvd_refl p) (Fl p)), h2, map_zero]
  have h3 : (c : Fl p) * ZMod.castHom (dvd_refl p) (Fl p) ((c : ZMod p)⁻¹) = 1 := by
    rw [← map_natCast (ZMod.castHom (dvd_refl p) (Fl p)) c, ← map_mul, mul_inv_cancel₀ h1, map_one]
  have h4 : piT z ∣ 1 := h3 ▸ dvd_mul_of_dvd_left h _
  rw [tilt_dvd_iff_nF_le, tiltNorm_pi_eq_rho hz, nF_one'] at h4
  exact absurd h4 (not_le.2 rho_lt)

theorem part1 {z : Fl p} (hz : IsZeta z) {γ : Γ p} {m : ℕ} (hε : EpsNear m γ) (x : Fl p) (k : ℕ)
    (hx : InV z x) (hk : piT z ^ k ∣ x) : piT z ^ (k + p ^ m - 1) ∣ σF γ x - x := by
  obtain ⟨c, hc⟩ := hx
  have hvan : ∀ j ≤ k, ∀ n < j, ((c n : ℕ) : Fl p) = 0 := by
    intro j
    induction j with
    | zero => intro _ n hn; omega
    | succ j ih =>
      intro hj n hn
      have ih' := ih (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
      · exact ih' n hn
      · have h1 : piT z ^ (n + 1) ∣ x := (pow_dvd_pow _ hj).trans hk
        have h3 : piT z ^ (n + 1) ∣ ∑ i ∈ Finset.range (n + 1), ((c i : ℕ) : Fl p) * piT z ^ i := by
          have := dvd_sub h1 (hc (n + 1)); simpa using this
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by rw [ih' i (Finset.mem_range.1 hi), zero_mul]),
          zero_add, pow_succ, mul_comm ((c n : ℕ) : Fl p)] at h3
        exact natCast_eq_zero_of_pi_dvd hz _ ((mul_dvd_mul_iff_left (pow_ne_zero _ (pi_ne_zero hz))).1 h3)
  have hpm : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.out.pos
  set N := k + p ^ m - 1 with hN
  have e : σF γ x - x = (σF γ (x - ∑ i ∈ Finset.range N, ((c i : ℕ) : Fl p) * piT z ^ i) -
      (x - ∑ i ∈ Finset.range N, ((c i : ℕ) : Fl p) * piT z ^ i)) +
      ∑ i ∈ Finset.range N, ((c i : ℕ) : Fl p) * (σF γ (piT z ^ i) - piT z ^ i) := by
    simp only [map_sub, map_sum, map_mul, map_natCast, mul_sub, Finset.sum_sub_distrib]; ring
  rw [e]
  refine dvd_add (dvd_sub (dvd_σF (hc N)) (hc N)) (Finset.dvd_sum fun i _ => ?_)
  by_cases hik : i < k
  · rw [hvan k le_rfl i hik, zero_mul]; exact dvd_zero _
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans (pow_step hz hε i)) _

end
end ArtinGaloisProofs.CyclotomicTiltDivisibility
