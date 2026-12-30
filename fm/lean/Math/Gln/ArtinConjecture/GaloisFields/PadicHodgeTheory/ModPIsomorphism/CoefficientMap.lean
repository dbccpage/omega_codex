import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ModPIsomorphism.UniformizerRatio
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus
namespace ArtinGaloisProofs.annulusQuotModPIsoCircle_holds
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem fr_pow (x : Fl p) (k : ℕ) : fr (x ^ k) = fr x ^ k := map_pow _ _ _

def fC (z : Fl p) (n : ℤ) (c : Fl p) : Fl p :=
  if 0 ≤ n then c * (wz z : Fl p) ^ n.toNat - fr c * rz z ^ n.toNat
  else (c * tiltOfP p ^ ((p - 1) * (-n).toNat) - fr c) * (((wz z)⁻¹ : (Fl p)ˣ) : Fl p) ^ (-n).toNat

theorem fC_natCast (z : Fl p) (k : ℕ) (c : Fl p) :
    fC z k c = c * (wz z : Fl p) ^ k - fr c * rz z ^ k := by
  rw [fC, if_pos (by omega), show ((k : ℤ)).toNat = k by omega]

theorem fC_neg_succ (z : Fl p) (k : ℕ) (c : Fl p) : fC z (-((k + 1 : ℕ) : ℤ)) c =
    (c * tiltOfP p ^ ((p - 1) * (k + 1)) - fr c) * (((wz z)⁻¹ : (Fl p)ˣ) : Fl p) ^ (k + 1) := by
  rw [fC, if_neg (by omega), show (-(-((k + 1 : ℕ) : ℤ))).toNat = k + 1 by omega]

theorem fC_map_add (z : Fl p) (n : ℤ) (a b : Fl p) : fC z n (a + b) = fC z n a + fC z n b := by
  have h : fr (a + b) = fr a + fr b := map_add _ _ _
  unfold fC
  split_ifs <;> rw [h] <;> ring

theorem coefficientMap_zero (z : Fl p) (n : ℤ) : fC z n 0 = 0 := by
  have h : fr (0 : Fl p) = 0 := map_zero _
  unfold fC
  split_ifs <;> rw [h] <;> ring

theorem r_eq (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) : fr (tiltOfP p) ^ (p - 1) * (wz z : Fl p) = rz z := by
  apply tilt_mul_left_cancel (fr_ne_zero (pflat_ne_zero (p := p)))
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have e : fr (tiltOfP p) * fr (tiltOfP p) ^ (p - 1) = tiltOfP p := by
    rw [← pow_succ', Nat.sub_add_cancel hp1]; exact fr_pow_p _
  have hw := varpi_eq_pflat_mul_wz z hz
  have hr := varpi_eq_fr_pflat_mul_rz z hz
  linear_combination (wz z : Fl p) * e - hw + hr

theorem fC_add_one_mul_eq_varpi_mul (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) (n : ℤ) (c : Fl p) :
    fC z (n + 1) ((if 0 ≤ n then tiltOfP p else tiltOfP p ^ p) * c) = ArtinGalois.FrobeniusAnnulusCircle.varpi z * fC z n c := by
  have hw := varpi_eq_pflat_mul_wz z hz
  have hr := varpi_eq_fr_pflat_mul_rz z hz
  have hww : (wz z : Fl p) * (((wz z)⁻¹ : (Fl p)ˣ) : Fl p) = 1 := Units.mul_inv _
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hpp : tiltOfP p ^ (p - 1) * tiltOfP p = tiltOfP p ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp1]
  rcases le_or_gt 0 n with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [if_pos h, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, fC_natCast, fC_natCast, fr_mul]
    linear_combination (-(c * (wz z : Fl p) ^ k)) * hw + (fr c * rz z ^ k) * hr
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n).toNat - 1, by omega⟩
    rw [if_neg (by omega), fC_neg_succ]
    rcases k with _ | m
    · rw [show -(((0 + 1 : ℕ)) : ℤ) + 1 = ((0 : ℕ) : ℤ) by omega, fC_natCast, fr_mul, fr_of_pow]
      simp only [pow_zero, mul_one, zero_add, pow_one]
      linear_combination (-((((wz z)⁻¹ : (Fl p)ˣ) : Fl p) * (c * tiltOfP p ^ (p - 1) - fr c))) * hw -
        (tiltOfP p * (c * tiltOfP p ^ (p - 1) - fr c)) * hww - c * hpp
    · rw [show -(((m + 1 + 1 : ℕ)) : ℤ) + 1 = -((m + 1 : ℕ) : ℤ) by omega, fC_neg_succ, fr_mul, fr_of_pow]
      have hA : tiltOfP p ^ ((p - 1) * (m + 1 + 1)) = tiltOfP p ^ (p - 1) * tiltOfP p ^ ((p - 1) * (m + 1)) := by
        rw [← pow_add]; congr 1; ring
      rw [hA, ← hpp]
      linear_combination (-(c * tiltOfP p ^ (p - 1) * tiltOfP p ^ ((p - 1) * (m + 1)) - fr c) *
          (((wz z)⁻¹ : (Fl p)ˣ) : Fl p) ^ (m + 1) * tiltOfP p) * hww +
        (-(c * tiltOfP p ^ (p - 1) * tiltOfP p ^ ((p - 1) * (m + 1)) - fr c) *
          (((wz z)⁻¹ : (Fl p)ˣ) : Fl p) ^ (m + 1) * (((wz z)⁻¹ : (Fl p)ˣ) : Fl p)) * hw


theorem fC_galois_action (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) (g : Γ p) (n : ℤ) (c : Fl p) :
    fC z n (σF g c * (((ratio p g)⁻¹ : (Fl p)ˣ) : Fl p) ^ n.toNat * ((ratio p g : Fl p) ^ p) ^ (-n).toNat) =
      σF g (fC z n c) * (((ArtinGalois.FrobeniusAnnulusCircle.ratio z g) ^ n : (Fl p)ˣ) : Fl p) := by
  have hv : (ratio p g : Fl p) * (((ratio p g)⁻¹ : (Fl p)ˣ) : Fl p) = 1 := Units.mul_inv _
  have hww : (wz z : Fl p) * (((wz z)⁻¹ : (Fl p)ˣ) : Fl p) = 1 := Units.mul_inv _
  have hρ : (ArtinGalois.FrobeniusAnnulusCircle.ratio z g : Fl p) * (((ArtinGalois.FrobeniusAnnulusCircle.ratio z g)⁻¹ : (Fl p)ˣ) : Fl p) = 1 := Units.mul_inv _
  have hσw := galois_mul_ratio_mul_ratio z hz g
  have hσr := galois_mul_frobenius_ratio_mul_ratio z hz g
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rcases le_or_gt 0 n with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [show (-(k : ℤ)).toNat = 0 by omega, show ((k : ℤ)).toNat = k by omega, pow_zero, mul_one, fC_natCast,
      fC_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_sub, map_mul, map_mul, map_pow, map_pow, σF_fr,
      fr_mul, fr_pow]
    have hv' : fr (ratio p g : Fl p) * fr (((ratio p g)⁻¹ : (Fl p)ˣ) : Fl p) = 1 := by
      rw [← fr_mul, hv]; exact map_one _
    have hA : σF g (wz z : Fl p) * (ArtinGalois.FrobeniusAnnulusCircle.ratio z g : Fl p) =
        (wz z : Fl p) * (((ratio p g)⁻¹ : (Fl p)ˣ) : Fl p) := by
      linear_combination (((ratio p g)⁻¹ : (Fl p)ˣ) : Fl p) * hσw -
        (σF g (wz z : Fl p) * (ArtinGalois.FrobeniusAnnulusCircle.ratio z g : Fl p)) * hv
    have hB : σF g (rz z) * (ArtinGalois.FrobeniusAnnulusCircle.ratio z g : Fl p) = rz z * fr (((ratio p g)⁻¹ : (Fl p)ˣ) : Fl p) := by
      linear_combination fr (((ratio p g)⁻¹ : (Fl p)ˣ) : Fl p) * hσr - (σF g (rz z) * (ArtinGalois.FrobeniusAnnulusCircle.ratio z g : Fl p)) * hv'
    have e : (σF g c * σF g (wz z : Fl p) ^ k - fr (σF g c) * σF g (rz z) ^ k) * (ArtinGalois.FrobeniusAnnulusCircle.ratio z g : Fl p) ^ k =
        σF g c * (σF g (wz z : Fl p) * (ArtinGalois.FrobeniusAnnulusCircle.ratio z g : Fl p)) ^ k -
          fr (σF g c) * (σF g (rz z) * (ArtinGalois.FrobeniusAnnulusCircle.ratio z g : Fl p)) ^ k := by ring
    rw [e, hA, hB]; ring
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n).toNat - 1, by omega⟩
    have hρn : (((ArtinGalois.FrobeniusAnnulusCircle.ratio z g) ^ (-((k + 1 : ℕ) : ℤ)) : (Fl p)ˣ) : Fl p) =
        (((ArtinGalois.FrobeniusAnnulusCircle.ratio z g)⁻¹ : (Fl p)ˣ) : Fl p) ^ (k + 1) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    rw [show (-((k + 1 : ℕ) : ℤ)).toNat = 0 by omega, show (-(-((k + 1 : ℕ) : ℤ))).toNat = k + 1 by omega,
      pow_zero, mul_one, fC_neg_succ, fC_neg_succ, hρn, fr_mul, fr_pow, fr_of_pow, map_mul, map_sub, map_mul, map_pow,
      map_pow, σF_fr, good]
    have hB : σF g (wz z : Fl p) * σF g (((wz z)⁻¹ : (Fl p)ˣ) : Fl p) = 1 := by rw [← map_mul, hww, map_one]
    have hC : σF g (((wz z)⁻¹ : (Fl p)ˣ) : Fl p) * (((ArtinGalois.FrobeniusAnnulusCircle.ratio z g)⁻¹ : (Fl p)ˣ) : Fl p) =
        (((wz z)⁻¹ : (Fl p)ˣ) : Fl p) * (ratio p g : Fl p) := by
      linear_combination (-(σF g (((wz z)⁻¹ : (Fl p)ˣ) : Fl p) * (((ArtinGalois.FrobeniusAnnulusCircle.ratio z g)⁻¹ : (Fl p)ˣ) : Fl p) *
          (((wz z)⁻¹ : (Fl p)ˣ) : Fl p))) * hσw +
        ((((wz z)⁻¹ : (Fl p)ˣ) : Fl p) * (ratio p g : Fl p)) * hB +
        ((((wz z)⁻¹ : (Fl p)ˣ) : Fl p) * (ratio p g : Fl p) * σF g (wz z : Fl p) *
          σF g (((wz z)⁻¹ : (Fl p)ˣ) : Fl p)) * hρ -
        (σF g (((wz z)⁻¹ : (Fl p)ˣ) : Fl p) * (((ArtinGalois.FrobeniusAnnulusCircle.ratio z g)⁻¹ : (Fl p)ˣ) : Fl p)) * hww
    have hD : σF g (((wz z)⁻¹ : (Fl p)ˣ) : Fl p) ^ (k + 1) * (((ArtinGalois.FrobeniusAnnulusCircle.ratio z g)⁻¹ : (Fl p)ˣ) : Fl p) ^ (k + 1) =
        (((wz z)⁻¹ : (Fl p)ˣ) : Fl p) ^ (k + 1) * (ratio p g : Fl p) ^ (k + 1) := by
      rw [← mul_pow, hC, mul_pow]
    have hv2 : (ratio p g : Fl p) ^ ((p - 1) * (k + 1)) * (ratio p g : Fl p) ^ (k + 1) =
        ((ratio p g : Fl p) ^ p) ^ (k + 1) := by
      rw [← pow_add, ← pow_mul]; congr 1; zify [hp1]; ring
    linear_combination (-(σF g c * (tiltOfP p * (ratio p g : Fl p)) ^ ((p - 1) * (k + 1)) - fr (σF g c))) * hD -
      (σF g c * tiltOfP p ^ ((p - 1) * (k + 1)) * (((wz z)⁻¹ : (Fl p)ˣ) : Fl p) ^ (k + 1)) * hv2

end
end ArtinGaloisProofs.annulusQuotModPIsoCircle_holds
