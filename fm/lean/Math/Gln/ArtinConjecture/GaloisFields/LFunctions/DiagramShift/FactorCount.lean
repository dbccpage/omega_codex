import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.SumOverKinds
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdlePieceShift
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

lemma arith (c0 p1 pf y2 b1 b2 b3 b4 b5 b6 b7 E Z : ℝ) (m r n s Nf : ℕ)
    (hp1 : 0 ≤ p1) (hpf : 0 ≤ pf) (hy2 : 0 ≤ y2) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (hb4 : 0 ≤ b4) (hb5 : 0 ≤ b5) (hb6 : 0 ≤ b6) (hb7 : 0 ≤ b7) (hE : 0 ≤ E) (hZ : 1 ≤ Z)
    (hcZeroLeOne : c0 ≤ 1) (hpOneLe : p1 ≤ Z) (pfle : pf ≤ Z ^ m) (hyTwoLeOne : y2 ≤ 1) (hboundOne : b1 ≤ Z) (hboundTwo : b2 ≤ Z)
    (hboundThree : b3 ≤ Z) (hboundFour : b4 ≤ Z) (hboundFive : b5 ≤ Z) (hboundSix : b6 ≤ Z) (hboundSeven : b7 ≤ Z)
    (hN : s + m + m * m + m + r + n + m + 1 + 2 * m ≤ Nf) :
    c0 * (p1 ^ s * (pf * (y2 * (((b1 ^ m) ^ m * b2 ^ m * b3 ^ r * b4 ^ n) * (b5 ^ m * E) * b6) * b7 ^ (2 * m)))) ≤
      Z ^ Nf * E := by
  have hZ0 : 0 ≤ Z := by linarith
  calc c0 * (p1 ^ s * (pf * (y2 * (((b1 ^ m) ^ m * b2 ^ m * b3 ^ r * b4 ^ n) * (b5 ^ m * E) * b6) * b7 ^ (2 * m))))
      ≤ 1 * (Z ^ s * (Z ^ m * (1 * (((Z ^ m) ^ m * Z ^ m * Z ^ r * Z ^ n) * (Z ^ m * E) * Z) * Z ^ (2 * m)))) := by
        gcongr
    _ = Z ^ (s + m + m * m + m + r + n + m + 1 + 2 * m) * E := by ring
    _ ≤ Z ^ Nf * E := by gcongr

lemma le_Z {T K Kb a cb : ℝ} (hT : 1 ≤ T) (hK : 0 ≤ K) (hKb : K ≤ Kb) (ha : a ≤ cb) : K * T ^ a ≤ Kb * T ^ cb :=
  mul_le_mul hKb (Real.rpow_le_rpow_of_exponent_le hT ha) (by positivity) (hK.trans hKb)

lemma c0_le (k : ℕ) : ‖((2 * Real.pi : ℂ) ^ k)⁻¹‖ ≤ 1 := by
  rw [norm_inv, norm_pow]
  have : (1 : ℝ) ≤ ‖(2 * Real.pi : ℂ)‖ := by
    have h : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    rw [h]; linarith [Real.pi_gt_three]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ this)

end ArtinGaloisProofs.IdlePieceShift
