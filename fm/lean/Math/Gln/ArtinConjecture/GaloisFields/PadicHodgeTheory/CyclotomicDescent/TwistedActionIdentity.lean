import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Iteration
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.NeumannSeries.ThetaExpansion
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.ComplementSubspace
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.AxSenTateTilt.DigitByDigitSplitting
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.step178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pi_of_varpi' {z : Fl p} {A B : ℕ} (h : B * p ≤ A * (p - 1)) {x : Fl p} (hx : varpi z ^ A ∣ x) :
    piT z ^ B ∣ x := by
  refine dvd_trans ?_ hx
  rw [ArtinGaloisProofs.gap178k.piT_eq_zr_sub_one_pow, ArtinGaloisProofs.gap178k.varpi_eq', ← pow_mul, ← pow_mul]
  exact pow_dvd_pow _ (by rw [Nat.mul_comm p B, Nat.mul_comm (p - 1) A]; exact h)

theorem varpi_of_pi' {z : Fl p} {A B : ℕ} (h : A * (p - 1) ≤ B * p) {x : Fl p} (hx : piT z ^ B ∣ x) :
    varpi z ^ A ∣ x := by
  refine dvd_trans ?_ hx
  rw [ArtinGaloisProofs.gap178k.piT_eq_zr_sub_one_pow, ArtinGaloisProofs.gap178k.varpi_eq', ← pow_mul, ← pow_mul]
  exact pow_dvd_pow _ (by rw [Nat.mul_comm p B, Nat.mul_comm (p - 1) A]; exact h)

theorem cancel_varpi {z : Fl p} (hz : IsZeta z) {k r : ℕ} {a : Fl p} (h : varpi z ^ (k + r) ∣ varpi z ^ r * a) :
    varpi z ^ k ∣ a := by
  rw [Nat.add_comm, pow_add] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (ArtinGaloisProofs.gap178k.varpi_ne hz))).1 h

theorem dvd_σF_iff' (g : Γ p) (a x : Fl p) : a ∣ σF g x ↔ a ∣ x := by
  rw [tilt_dvd_iff_nF_le, tilt_dvd_iff_nF_le, ArtinGaloisProofs.CircleCohomologyDescent.tiltNorm_galois₆]

theorem exB (A : ℕ) : ∃ B : ℕ, B * p ≤ A * (p - 1) ∧ A * (p - 1) < B * p + p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  exact ⟨A * (p - 1) / p, Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hp⟩

theorem exists_q (n : ℤ) : ∃ q : ℤ, n + ((rX p n : ℕ) : ℤ) = (p : ℤ) * q := by
  have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h0 : 0 ≤ (-n) % (p : ℤ) := Int.emod_nonneg _ hp.ne'
  have h1 : ((rX p n : ℕ) : ℤ) = (-n) % (p : ℤ) := by unfold rX; exact Int.toNat_of_nonneg h0
  refine ⟨-((-n) / (p : ℤ)), ?_⟩
  have := Int.emod_add_mul_ediv (-n) (p : ℤ)
  rw [h1]; linarith

theorem zpow_sub_one_dvd {a : Fl p} (U : (Fl p)ˣ) (h : a ∣ (U : Fl p) - 1) (q : ℤ) :
    a ∣ ((U ^ q : (Fl p)ˣ) : Fl p) - 1 := by
  have hn : ∀ n : ℕ, a ∣ ((U : Fl p) ^ n) - 1 := fun n => by
    simpa [one_pow] using h.trans (sub_dvd_pow_sub_pow (U : Fl p) 1 n)
  rcases q with n | n
  · simpa [zpow_natCast, Units.val_pow_eq_pow_val] using hn n
  · rw [zpow_negSucc]
    have e : (((U ^ (n + 1))⁻¹ : (Fl p)ˣ) : Fl p) - 1 =
        -(((U ^ (n + 1))⁻¹ : (Fl p)ˣ) : Fl p) * (((U ^ (n + 1) : (Fl p)ˣ) : Fl p) - 1) := by
      linear_combination Units.inv_mul (U ^ (n + 1))
    rw [e]
    have h2 : a ∣ ((U ^ (n + 1) : (Fl p)ˣ) : Fl p) - 1 := by simpa [Units.val_pow_eq_pow_val] using hn (n + 1)
    exact Dvd.dvd.mul_left h2 _

theorem key_id (z : Fl p) (γ : Γ p) (f : Fl p) (n : ℤ) (r : ℕ) :
    varpi z ^ r * (σF γ f * (((ratio z γ) ^ n : (Fl p)ˣ) : Fl p) - f) =
      σF γ (f * varpi z ^ r) * (((ratio z γ) ^ (n + (r : ℤ)) : (Fl p)ˣ) : Fl p) - f * varpi z ^ r := by
  have hs : varpi z ^ r = (σF γ (varpi z)) ^ r * ((ratio z γ : Fl p)) ^ r := by
    rw [← mul_pow, ← ArtinGaloisProofs.CircleCohomologyDescent.ratio_spec]
  rw [map_mul, map_pow, zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, hs]
  ring

end
end ArtinGaloisProofs.step178
