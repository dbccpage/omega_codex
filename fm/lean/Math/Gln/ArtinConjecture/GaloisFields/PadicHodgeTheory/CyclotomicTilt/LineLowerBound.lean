import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.CyclotomicCharacterNorm
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Tilt Polynomial
open ArtinGaloisProofs.CyclotomicTiltDivisibility (ZetaFlatScaledPower zetaFlatScaledPower_add sigmaF_Zc_eq_Zc_chi_mul tiltNorm_zetaFlatScaledPower_sub_one z0)
namespace ArtinGaloisProofs.CyclotomicTiltInjectivity
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {z : Fl p}

theorem step3 (hz : IsZeta z) (hp7 : 7 ≤ p) {m k N : ℕ} (hm : 2 ≤ m) (hk : m ≤ k) {g : Γ p} (hεg : EpsNear k g)
    {w V : Fl p} (hV : InV z V) {D : ℝ} (hD : D ≤ ((p ^ (m - 1) : ℕ) : ℝ))
    (hw : nF (w - 1) = rho p ^ D) (h : piT z ^ N ∣ w * σF g V - V) : piT z ^ (N - p ^ (m - 1)) ∣ V := by
  by_cases hV0 : V = 0
  · rw [hV0]; exact dvd_zero _
  obtain ⟨o, ho⟩ := exists_tiltNorm_eq_rho_pow hz (InClosureIntPolynomials.inClosureIntPolynomials_of_inV hV) hV0
  have hoV : piT z ^ o ∣ V := (dvd_iff hz o V).2 ho.le
  have h1 := (dvd_iff hz _ _).1 (ArtinGaloisProofs.CyclotomicTiltDivisibility.part1 hz hεg V o hV hoV)
  have hpm : p ^ (m - 1) + 1 < p ^ k - 1 := by
    have a1 : p ^ m ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hk
    have a2 : p ^ m = p * p ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
    have a3 : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ hp.out.pos
    have a4 : 7 * p ^ (m - 1) ≤ p * p ^ (m - 1) := Nat.mul_le_mul_right _ hp7
    omega
  have e : w * σF g V - V = (w - 1) * σF g V + (σF g V - V) := by ring
  have hmain : nF ((w - 1) * σF g V) = rho p ^ (D + o) := by
    rw [tiltNorm_mul₂, ArtinGaloisProofs.CyclotomicTiltDivisibility.tiltNorm_galois_eq, hw, ho, Real.rpow_add rho_pos, Real.rpow_natCast]
  have hlt : nF (σF g V - V) < nF ((w - 1) * σF g V) := by
    rw [hmain]
    calc nF (σF g V - V) ≤ rho p ^ (o + p ^ k - 1) := h1
      _ = rho p ^ (((o + p ^ k - 1 : ℕ)) : ℝ) := (Real.rpow_natCast _ _).symm
      _ < rho p ^ (D + o) := by
        refine Real.rpow_lt_rpow_of_exponent_gt rho_pos rho_lt ?_
        have : ((o + p ^ k - 1 : ℕ) : ℝ) = (o : ℝ) + ((p ^ k - 1 : ℕ) : ℝ) := by
          rw [← Nat.cast_add]; congr 1; have := Nat.one_le_pow k p hp.out.pos; omega
        rw [this]
        have h2 : ((p ^ (m - 1) : ℕ) : ℝ) < ((p ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : p ^ (m - 1) < p ^ k - 1)
        linarith
  have h3 := (dvd_iff hz N _).1 h
  rw [e, tiltNorm_add_eq_left hlt, hmain, ← Real.rpow_natCast (rho p) N] at h3
  have h4 : (N : ℝ) ≤ D + o := (Real.rpow_le_rpow_left_iff_of_base_lt_one rho_pos rho_lt).1 h3
  have h5 : N ≤ p ^ (m - 1) + o := by
    have : (N : ℝ) ≤ ((p ^ (m - 1) + o : ℕ) : ℝ) := by push_cast at hD ⊢; linarith
    exact_mod_cast this
  exact (pow_dvd_pow _ (by omega)).trans hoV

theorem chi_norm (g : Γ p) : ‖chi g‖ = 1 := by
  unfold chi; exact PadicInt.norm_units _

theorem not_dvd_appr (g : Γ p) {J : ℕ} (hJ : 1 ≤ J) : ¬ p ∣ (chi g).appr J := by
  intro h
  have h1 := PadicInt.appr_spec J (chi g)
  rw [Ideal.mem_span_singleton] at h1
  have h2 : (p : ℤ_[p]) ∣ chi g := by
    have a : (p : ℤ_[p]) ∣ (((chi g).appr J : ℕ) : ℤ_[p]) := by exact_mod_cast (Nat.cast_dvd_cast h)
    have b : (p : ℤ_[p]) ∣ (p : ℤ_[p]) ^ J := dvd_pow_self _ (by omega)
    have := dvd_add (b.trans h1) a
    simpa using this
  have := (PadicInt.norm_lt_one_iff_dvd _).2 h2
  rw [chi_norm] at this
  exact lt_irrefl _ this

theorem dvd_mod_iff' {A J k e : ℕ} (hA : ¬ p ∣ A) (hk : k ≤ J) : p ^ k ∣ e * A % p ^ J ↔ p ^ k ∣ e := by
  rw [Nat.dvd_mod_iff (Nat.pow_dvd_pow p hk)]
  have hc : Nat.Coprime (p ^ k) A := Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hA)
  exact hc.dvd_mul_right

end
end ArtinGaloisProofs.CyclotomicTiltInjectivity
