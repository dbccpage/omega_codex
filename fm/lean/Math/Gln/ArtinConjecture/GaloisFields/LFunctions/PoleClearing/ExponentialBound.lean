import Gln.ArtinConjecture.GaloisFields.LFunctions.PoleClearing.PolynomialBound
set_option autoImplicit false
open Complex Filter Topology Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.BlockClearingProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGalois.BadPairingLineShift ArtinGalois.BlockClearingSplit

theorem bound_conv {h m R : ℕ} (hmR : m ≤ R) {SS L V a M₀ e Cp C : ℝ} (hL : 0 ≤ L) (hV : 0 ≤ V)
    (hSS : 0 ≤ SS) (hSSL : SS ≤ a * L) (ha : 0 ≤ a) (he : 0 ≤ e) (hCp : 0 ≤ Cp)
    (hC : 4 * R * a + 4 * R * a * h + e * h * R ≤ C) (hC2 : Cp * h * R ≤ C) :
    Real.exp (4 * m * SS) * ∏ _k : Fin h, (Real.exp (3 * m * SS) *
      ∏ _j : Fin m, (max (M₀ * Real.exp (e * L + Cp * V)) 1 * Real.exp SS)) ≤
      max M₀ 1 ^ (h * R) * Real.exp (C * L + C * V) := by
  have hK : 1 ≤ max M₀ 1 := le_max_right _ _
  have h1 : max (M₀ * Real.exp (e * L + Cp * V)) 1 ≤ max M₀ 1 * Real.exp (e * L + Cp * V) :=
    max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      (one_le_mul_of_one_le_of_one_le hK (Real.one_le_exp (by positivity)))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hm : (m : ℝ) ≤ R := by exact_mod_cast hmR
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  calc Real.exp (4 * m * SS) * (Real.exp (3 * m * SS) * (max (M₀ * Real.exp (e * L + Cp * V)) 1 * Real.exp SS) ^ m) ^ h
      ≤ Real.exp (4 * m * SS) * (Real.exp (3 * m * SS) * (max M₀ 1 * Real.exp (e * L + Cp * V) * Real.exp SS) ^ m) ^ h := by
        gcongr
    _ = max M₀ 1 ^ (m * h) * Real.exp (4 * m * SS + h * (3 * m * SS + m * (e * L + Cp * V + SS))) := by
        rw [mul_assoc (max M₀ 1), ← Real.exp_add, Real.exp_add (4 * m * SS), Real.exp_nat_mul _ h,
          Real.exp_add (3 * m * SS), Real.exp_nat_mul _ m, pow_mul]
        ring
    _ ≤ max M₀ 1 ^ (h * R) * Real.exp (C * L + C * V) := by
        refine mul_le_mul (pow_le_pow_right₀ hK (by rw [mul_comm]; exact Nat.mul_le_mul_left h hmR))
          (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
        have a1 : (m : ℝ) * SS ≤ R * (a * L) := mul_le_mul hm hSSL hSS (by positivity)
        have a2 : (h : ℝ) * (m * SS) ≤ h * (R * (a * L)) := mul_le_mul_of_nonneg_left a1 hh0
        have a3 : (h : ℝ) * (m * (e * L)) ≤ h * (R * (e * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (by positivity)) hh0
        have a4 : (h : ℝ) * (m * (Cp * V)) ≤ h * (R * (Cp * V)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (by positivity)) hh0
        have b1 : (4 * R * a + 4 * R * a * h + e * h * R) * L ≤ C * L := mul_le_mul_of_nonneg_right hC hL
        have b2 : (Cp * h * R) * V ≤ C * V := mul_le_mul_of_nonneg_right hC2 hV
        nlinarith

end ArtinGaloisProofs.BlockClearingProof
