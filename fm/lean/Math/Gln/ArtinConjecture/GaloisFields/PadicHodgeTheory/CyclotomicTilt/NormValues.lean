import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.PolynomialApproximation
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Tilt Polynomial
namespace ArtinGaloisProofs.CyclotomicTiltInjectivity
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {z : Fl p}

theorem dvd_iff (hz : IsZeta z) (N : ℕ) (x : Fl p) : piT z ^ N ∣ x ↔ nF x ≤ rho p ^ N := by
  rw [tilt_dvd_iff_nF_le, tiltNorm_pow₃, ArtinGaloisProofs.CyclotomicTiltDivisibility.tiltNorm_pi_eq_rho hz]

theorem tiltNorm_add_eq_left {a b : Fl p} (h : nF b < nF a) : nF (a + b) = nF a := by
  refine le_antisymm ((tiltNorm_add_le_max a b).trans (max_le le_rfl h.le)) ?_
  have h2 := tiltNorm_sub_le_max₂ (a + b) b
  rw [add_sub_cancel_right] at h2
  rcases le_max_iff.1 h2 with h3 | h3
  · exact h3
  · exact absurd h3 (not_le.2 h)

theorem tiltNorm_sum_lt {ι : Type} (s : Finset ι) (f : ι → Fl p) {B : ℝ} (hB : 0 < B) (h : ∀ i ∈ s, nF (f i) < B) :
    nF (∑ i ∈ s, f i) < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [tiltNorm_zero] using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (tiltNorm_add_le_max _ _).trans_lt (max_lt (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem tiltNorm_intCast {k : ℤ} (hk : (k : Fl p) ≠ 0) : nF (k : Fl p) = 1 := by
  have e : (k : Fl p) = ZMod.castHom (dvd_refl p) (Fl p) (k : ZMod p) := by simp
  have h1 : (k : ZMod p) ≠ 0 := by intro h; apply hk; rw [e, h, map_zero]
  have h3 : (k : Fl p) * ZMod.castHom (dvd_refl p) (Fl p) ((k : ZMod p)⁻¹) = 1 := by
    rw [e, ← map_mul, mul_inv_cancel₀ h1, map_one]
  have h4 := congrArg nF h3
  rw [tiltNorm_mul₂, tiltNorm_one₃] at h4
  have a1 := tiltNorm_le_one₃ (k : Fl p)
  have a2 := tiltNorm_le_one₃ (ZMod.castHom (dvd_refl p) (Fl p) ((k : ZMod p)⁻¹))
  have a3 := tiltNorm_nonneg₄ (k : Fl p)
  nlinarith

theorem pow_dvd_aeval_or_nF_eq_rho_pow (hz : IsZeta z) (N : ℕ) : ∀ q : ℤ[X], piT z ^ N ∣ aeval (piT z) q ∨
    ∃ n < N, nF (aeval (piT z) q) = rho p ^ n := by
  induction N with
  | zero => intro q; left; simp
  | succ N ih =>
    intro q
    have eq : aeval (piT z) q = piT z * aeval (piT z) (divX q) + ((q.coeff 0 : ℤ) : Fl p) := by
      conv_lhs => rw [← X_mul_divX_add q]
      simp
    by_cases h0 : ((q.coeff 0 : ℤ) : Fl p) = 0
    · rw [eq, h0, add_zero]
      rcases ih (divX q) with h | ⟨n, hn, h⟩
      · left; rw [pow_succ']; exact mul_dvd_mul_left _ h
      · right; refine ⟨n + 1, by omega, ?_⟩
        rw [tiltNorm_mul₂, h, ArtinGaloisProofs.CyclotomicTiltDivisibility.tiltNorm_pi_eq_rho hz, pow_succ']
    · right; refine ⟨0, by omega, ?_⟩
      rw [eq, add_comm, tiltNorm_add_eq_left, tiltNorm_intCast h0, pow_zero]
      rw [tiltNorm_intCast h0, tiltNorm_mul₂, ArtinGaloisProofs.CyclotomicTiltDivisibility.tiltNorm_pi_eq_rho hz]
      calc rho p * nF (aeval (piT z) (divX q)) ≤ rho p * 1 :=
            mul_le_mul_of_nonneg_left (tiltNorm_le_one₃ _) rho_pos.le
        _ < 1 := by rw [mul_one]; exact rho_lt

theorem exists_tiltNorm_eq_rho_pow (hz : IsZeta z) {x : Fl p} (hx : InClosureIntPolynomials z x) (h0 : x ≠ 0) : ∃ n, nF x = rho p ^ n := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (tiltNorm_pos h0) (rho_lt (p := p))
  obtain ⟨q, hq⟩ := hx N
  rcases pow_dvd_aeval_or_nF_eq_rho_pow hz N q with h | ⟨n, hn, h⟩
  · have := (dvd_iff hz N x).1 (by simpa using dvd_add hq h)
    exact absurd this (not_le.2 hN)
  · refine ⟨n, ?_⟩
    have h1 := (dvd_iff hz N _).1 hq
    have h2 : rho p ^ N < rho p ^ n := pow_lt_pow_right_of_lt_one₀ rho_pos rho_lt hn
    rw [show x = aeval (piT z) q + (x - aeval (piT z) q) by ring, tiltNorm_add_eq_left (by rw [h]; exact h1.trans_lt h2), h]

end
end ArtinGaloisProofs.CyclotomicTiltInjectivity
