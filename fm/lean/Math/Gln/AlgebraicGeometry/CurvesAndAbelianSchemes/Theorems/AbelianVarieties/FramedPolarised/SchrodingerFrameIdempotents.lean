import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.LevelGroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaLevel.SchrodingerCommutantScalar
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaLevel.SchrodingerMatrixMultiplicative
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.AdaptedFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.GroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.MulAction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.OneAction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.ActionLinear
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.CommutatorScalar
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Idempotents.RootOfUnityIdempotents
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.ChangeOfFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.SchrodingerFrameAction
section
namespace FermatProofs.S_AlgebraicGeometry_ThetaLevel_exists_completeOrthogonalIdempotents_smul_eq_smul_schrodMat_of_forall_mul_schrodMat_eq_smul

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped BigOperators
open AlgebraicGeometry AlgebraicGeometry.ThetaLevel

namespace TN
namespace ThetaNormalMatrix

variable {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (B : Type) [CommRing B] (ω : B)

theorem pow_two_d (ζ : B) (hζ : ζ ^ d = 1) (hω : ω ^ 2 = ζ) : ω ^ (2 * d) = 1 := by
  rw [pow_mul, hω, hζ]

theorem thetaChar_apply (k h : LevelGroupAuxType δ) : thetaChar δ d B ω k h = omegaPow d B ω (pair δ d k h) := rfl

theorem thetaChar_add_right (h2d : ω ^ (2 * d) = 1) (k a b : LevelGroupAuxType δ) :
    thetaChar δ d B ω k (a + b) = thetaChar δ d B ω k a * thetaChar δ d B ω k b := by
  simp only [thetaChar_apply, pair_add_right, omegaPow_add d B ω h2d]

theorem thetaChar_add_left (h2d : ω ^ (2 * d) = 1) (k l a : LevelGroupAuxType δ) :
    thetaChar δ d B ω (k + l) a = thetaChar δ d B ω k a * thetaChar δ d B ω l a := by
  simp only [thetaChar_apply, pair_add_left, omegaPow_add d B ω h2d]

theorem thetaChar_zero_right (k : LevelGroupAuxType δ) : thetaChar δ d B ω k 0 = 1 := by
  simp only [thetaChar_apply, pair_zero_right, omegaPow_zero]

theorem thetaChar_zero_left (a : LevelGroupAuxType δ) : thetaChar δ d B ω 0 a = 1 := by
  simp only [thetaChar_apply, pair_zero_left, omegaPow_zero]

theorem thetaChar_comm (k h : LevelGroupAuxType δ) : thetaChar δ d B ω k h = thetaChar δ d B ω h k := by
  simp only [thetaChar_apply, pair_comm]

theorem thetaChar_neg_mul_self (h2d : ω ^ (2 * d) = 1) (k a : LevelGroupAuxType δ) :
    thetaChar δ d B ω k (-a) * thetaChar δ d B ω k a = 1 := by
  rw [← thetaChar_add_right δ d B ω h2d, neg_add_cancel, thetaChar_zero_right]

theorem thetaChar_neg_right (k a : LevelGroupAuxType δ) : thetaChar δ d B ω k (-a) = thetaChar δ d B ω (-k) a := by
  simp only [thetaChar_apply, pair_neg_right, pair_neg_left]

theorem card_indexGroup_eq (hδd : ∏ i, δ i = d) : Fintype.card (LevelGroupAuxType δ) = d := by
  rw [← hδd]
  simp [LevelGroupAuxType, Fintype.card_pi, ZMod.card]

theorem exists_isUnit_one_sub_thetaChar (hδd : ∏ i, δ i = d) (ζ : B) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ) (x : LevelGroupAuxType δ) (hx : x ≠ 0) :
    ∃ k : LevelGroupAuxType δ, IsUnit (1 - omegaPow d B ω (pair δ d k x)) := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (funext hcon)
  refine ⟨Pi.single i₀ 1, ?_⟩
  have hdvd : δ i₀ ∣ d := hδd ▸ Finset.dvd_prod_of_mem δ (Finset.mem_univ i₀)
  have hdvd2 : δ i₀ ∣ 2 * d := Dvd.dvd.mul_left hdvd 2
  have hpair : pair δ d (Pi.single i₀ 1) x = iota δ d i₀ (x i₀) := by
    rw [pair, Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  obtain ⟨m, hm⟩ := hdvd
  set v : ℕ := (x i₀).val with hv
  have hvpos : 0 < v := by
    rw [hv, Nat.pos_iff_ne_zero]; exact fun h0 => hi₀ ((ZMod.val_eq_zero _).mp h0)
  have hvlt : v < δ i₀ := ZMod.val_lt _
  have hcast : (x i₀ : ZMod (δ i₀)) = ((v : ℕ) : ZMod (δ i₀)) := by rw [hv, ZMod.natCast_zmod_val]
  have hq : 2 * d / δ i₀ = 2 * m := by
    rw [hm, show 2 * (δ i₀ * m) = (2 * m) * δ i₀ by ring, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (NeZero.ne _))]
  have hval : iota δ d i₀ (x i₀) = ((2 * (m * v) : ℕ) : ZMod (2 * d)) := by
    rw [hcast, iota_natCast δ d i₀ hdvd2, hq]; push_cast; ring
  have h2d : ω ^ (2 * d) = 1 := by rw [pow_mul, hω, hζ]
  rw [hpair, hval, omegaPow_natCast d B ω h2d, pow_mul, hω]
  have hm0 : m ≠ 0 := by rintro rfl; exact NeZero.ne d (by rw [hm, mul_zero])
  have hmv1 : 0 < m * v := Nat.mul_pos (Nat.pos_of_ne_zero hm0) hvpos
  have hmv2 : m * v < d := by
    calc m * v < m * δ i₀ := Nat.mul_lt_mul_of_pos_left hvlt (Nat.pos_of_ne_zero hm0)
      _ = d := by rw [hm, mul_comm]
  exact hζu _ hmv1 hmv2

theorem sum_thetaChar (hδd : ∏ i, δ i = d) (ζ : B) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ) (k : LevelGroupAuxType δ) :
    ∑ a, thetaChar δ d B ω k a = if k = 0 then (d : B) else 0 := by
  classical
  have h2d := pow_two_d d B ω ζ hζ hω
  split_ifs with hk
  · subst hk
    simp only [thetaChar_zero_left, Finset.sum_const, Finset.card_univ, card_indexGroup_eq δ d hδd, nsmul_eq_mul, mul_one]
  · obtain ⟨x, hxu⟩ := exists_isUnit_one_sub_thetaChar δ d B ω hδd ζ hζ hζu hω k hk

    have hshift : ∑ a, thetaChar δ d B ω k a = ∑ a, thetaChar δ d B ω k (a + x) :=
      (Fintype.sum_equiv (Equiv.addRight x) _ _ (fun a => rfl)).symm
    have hfac : ∑ a, thetaChar δ d B ω k (a + x) = thetaChar δ d B ω k x * ∑ a, thetaChar δ d B ω k a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [thetaChar_add_right δ d B ω h2d, mul_comm]
    have hkey : (1 - omegaPow d B ω (pair δ d x k)) * ∑ a, thetaChar δ d B ω k a = 0 := by
      rw [pair_comm, ← thetaChar_apply, sub_mul, one_mul, ← hfac, ← hshift, sub_self]
    exact (hxu.mul_right_eq_zero).mp hkey

noncomputable def four (dinv : B) (lam : LevelGroupAuxType δ → B) (k : LevelGroupAuxType δ) : B :=
  dinv * ∑ a, lam a * thetaChar δ d B ω k (-a)

theorem mul_four (h2d : ω ^ (2 * d) = 1) (dinv : B) (lam : LevelGroupAuxType δ → B)
    (hmul : ∀ a b, lam (a + b) = lam a * lam b) (k b : LevelGroupAuxType δ) :
    lam b * four δ d B ω dinv lam k = thetaChar δ d B ω k b * four δ d B ω dinv lam k := by
  classical
  have key : lam b * ∑ a, lam a * thetaChar δ d B ω k (-a) =
      thetaChar δ d B ω k b * ∑ a, lam a * thetaChar δ d B ω k (-a) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [Fintype.sum_equiv (Equiv.addRight b) (fun a => lam b * (lam a * thetaChar δ d B ω k (-a)))
      (fun c => lam c * thetaChar δ d B ω k (b - c)) (fun a => by
        simp only [Equiv.coe_addRight]
        rw [hmul, show b - (a + b) = -a by abel]; ring)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [show b - c = b + -c by abel, thetaChar_add_right δ d B ω h2d]; ring
  simp only [four]
  rw [mul_left_comm, key, mul_left_comm]

theorem sum_four (hδd : ∏ i, δ i = d) (ζ : B) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ)
    (dinv : B) (hdinv : dinv * (d : B) = 1) (lam : LevelGroupAuxType δ → B) (h0 : lam 0 = 1) :
    ∑ k, four δ d B ω dinv lam k = 1 := by
  classical
  simp only [four]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have inner : ∀ a : LevelGroupAuxType δ, ∑ k, lam a * thetaChar δ d B ω k (-a) = lam a * (if -a = 0 then (d : B) else 0) := by
    intro a
    rw [← Finset.mul_sum]
    congr 1
    rw [← sum_thetaChar δ d B ω hδd ζ hζ hζu hω (-a)]
    exact Finset.sum_congr rfl fun k _ => thetaChar_comm δ d B ω k (-a)
  simp_rw [inner]
  rw [Finset.sum_eq_single (0 : LevelGroupAuxType δ)]
  · simp [h0, mul_comm, hdinv]
  · intro a _ ha
    rw [if_neg (by simpa using ha), mul_zero]
  · intro hh; exact absurd (Finset.mem_univ _) hh

theorem four_mul_four (hδd : ∏ i, δ i = d) (ζ : B) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ)
    (dinv : B) (lam : LevelGroupAuxType δ → B)
    (hmul : ∀ a b, lam (a + b) = lam a * lam b) (k l : LevelGroupAuxType δ) (hkl : k ≠ l) :
    four δ d B ω dinv lam k * four δ d B ω dinv lam l = 0 := by
  classical
  have h2d := pow_two_d d B ω ζ hζ hω

  rw [mul_comm]
  have step : four δ d B ω dinv lam l * four δ d B ω dinv lam k =
      dinv * four δ d B ω dinv lam k * ∑ a, thetaChar δ d B ω (k - l) a := by
    conv_lhs => rw [four]
    rw [mul_assoc, Finset.sum_mul, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, mul_comm (thetaChar δ d B ω l (-a)), ← mul_assoc (lam a), mul_four δ d B ω h2d dinv lam hmul k a,
      show k - l = k + -l by abel, thetaChar_add_left δ d B ω h2d, ← thetaChar_neg_right]
    ring
  rw [step, sum_thetaChar δ d B ω hδd ζ hζ hζu hω, if_neg (sub_ne_zero.mpr hkl), mul_zero]

theorem completeOrthogonalIdempotents_four (hδd : ∏ i, δ i = d) (ζ : B) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ)
    (dinv : B) (hdinv : dinv * (d : B) = 1) (lam : LevelGroupAuxType δ → B) (h0 : lam 0 = 1)
    (hmul : ∀ a b, lam (a + b) = lam a * lam b) :
    CompleteOrthogonalIdempotents (four δ d B ω dinv lam) := by
  rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
  exact ⟨fun k l hkl => four_mul_four δ d B ω hδd ζ hζ hζu hω dinv lam hmul k l hkl,
    sum_four δ d B ω hδd ζ hζ hζu hω dinv hdinv lam h0⟩

end TN.ThetaNormalMatrix

namespace TN
namespace ThetaNormalMatrix

variable {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (B : Type) [CommRing B] (ω : B) {n : ℕ}
  (e : Fin n ≃ LevelGroupAuxType δ)

theorem schrodMat_smul_base (h2d : ω ^ (2 * d) = 1) (z : Heis δ d) :
    schrodMat δ d B ω e z = omegaPow d B ω z.a • schrodMat δ d B ω e ⟨0, z.h, z.k⟩ := by
  ext i j
  simp only [schrodMat_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with hij
  · rw [zero_add, omegaPow_add d B ω h2d]
  · rw [mul_zero]

theorem theta_mul_eta (h k : LevelGroupAuxType δ) : (Heis.theta h * Heis.eta k : Heis δ d) = ⟨0, h, k⟩ := by
  refine Heis.ext ?_ ?_ ?_ <;> simp [Heis.theta, Heis.eta, pair_zero_right]

theorem schrodMat_cen (h2d : ω ^ (2 * d) = 1) (a : ZMod (2 * d)) :
    schrodMat δ d B ω e (Heis.cen a) = omegaPow d B ω a • (1 : Matrix (Fin n) (Fin n) B) := by
  rw [schrodMat_smul_base δ d B ω e h2d, Heis.cen_a]
  congr 1
  rw [← (schrodMat_one_and_schrodMat_mul δ d B ω h2d e).1]
  rfl

theorem eq_zero_of_smul_eq_zero_of_isUnit (i₀ : Fin n) (c : B) (M : Matrix (Fin n) (Fin n) B) (hM : IsUnit M)
    (h : c • M = 0) : c = 0 := by
  obtain ⟨u, rfl⟩ := hM
  have h1 : c • (1 : Matrix (Fin n) (Fin n) B) = 0 := by
    rw [← u.mul_inv, ← Matrix.smul_mul, h, Matrix.zero_mul]
  have h2 := congrFun (congrFun h1 i₀) i₀
  simpa using h2

theorem char_of_proj_comm (i₀ : Fin n) (P : LevelGroupAuxType δ → Matrix (Fin n) (Fin n) B) (hP0 : P 0 = 1)
    (hPmul : ∀ a b, P (a + b) = P a * P b) (hPu : ∀ a, IsUnit (P a))
    (T : Matrix (Fin n) (Fin n) B) (hT : IsUnit T) (lam : LevelGroupAuxType δ → B)
    (hc : ∀ a, T * P a = lam a • (P a * T)) :
    lam 0 = 1 ∧ ∀ a b, lam (a + b) = lam a * lam b := by
  constructor
  · have h := hc 0
    rw [hP0, Matrix.mul_one, Matrix.one_mul] at h
    have h' : (1 - lam 0) • T = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    have := eq_zero_of_smul_eq_zero_of_isUnit B i₀ _ T hT h'
    exact (sub_eq_zero.mp this).symm
  · intro a b
    have h1 : T * P (a + b) = (lam a * lam b) • (P (a + b) * T) := by
      rw [hPmul, ← Matrix.mul_assoc, hc a, Matrix.smul_mul, Matrix.mul_assoc, hc b, Matrix.mul_smul, smul_smul,
        Matrix.mul_assoc]
    have h2 := hc (a + b)
    have h3 : (lam (a + b) - lam a * lam b) • (P (a + b) * T) = 0 := by
      rw [sub_smul, ← h1, ← h2, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_smul_eq_zero_of_isUnit B i₀ _ _ ((hPu _).mul hT) h3)

theorem piece_comm (ζ : B) (hζ : ζ ^ d = 1) (hω : ω ^ 2 = ζ)
    (T : Matrix (Fin n) (Fin n) B) (lam mu : LevelGroupAuxType δ → B)
    (hθ : ∀ h' : LevelGroupAuxType δ, T * schrodMat δ d B ω e (Heis.theta h') = lam h' • (schrodMat δ d B ω e (Heis.theta h') * T))
    (hη : ∀ k' : LevelGroupAuxType δ, T * schrodMat δ d B ω e (Heis.eta k') = mu k' • (schrodMat δ d B ω e (Heis.eta k') * T))
    (h k : LevelGroupAuxType δ) (ε : B) (hεl : ∀ h', ε * lam h' = thetaChar δ d B ω k h' * ε)
    (hεm : ∀ k', ε * mu k' = thetaChar δ d B ω (-h) k' * ε) (z : Heis δ d) :
    (ε • (T * schrodMat δ d B ω e (⟨0, h, k⟩ : Heis δ d)⁻¹)) * schrodMat δ d B ω e z =
      schrodMat δ d B ω e z * (ε • (T * schrodMat δ d B ω e (⟨0, h, k⟩ : Heis δ d)⁻¹)) := by
  have h2d := pow_two_d d B ω ζ hζ hω
  have HM := schrodMat_one_and_schrodMat_mul δ d B ω h2d e
  set w : Heis δ d := ⟨0, h, k⟩ with hw

  have R1 : ∀ h', schrodMat δ d B ω e (Heis.theta h') * schrodMat δ d B ω e w⁻¹ = omegaPow d B ω (pair δ d k h') • (schrodMat δ d B ω e w⁻¹ * schrodMat δ d B ω e (Heis.theta h')) := by
    intro h'
    rw [← HM.2, ← HM.2, schrodMat_smul_base δ d B ω e h2d (Heis.theta h' * w⁻¹),
      schrodMat_smul_base δ d B ω e h2d (w⁻¹ * Heis.theta h'), smul_smul, ← omegaPow_add d B ω h2d]
    congr 2
    · simp only [Heis.mul_a, Heis.inv_a, Heis.theta_a, Heis.theta_k, Heis.theta_h, Heis.inv_k, Heis.inv_h, hw,
        pair_zero_left, pair_neg_left]; abel
    · refine Heis.ext rfl ?_ ?_ <;>
        simp only [Heis.mul_h, Heis.mul_k, Heis.inv_h, Heis.inv_k, Heis.theta_h, Heis.theta_k] <;> abel
  have R2 : ∀ k', schrodMat δ d B ω e w⁻¹ * schrodMat δ d B ω e (Heis.eta k') = omegaPow d B ω (pair δ d k' h) • (schrodMat δ d B ω e (Heis.eta k') * schrodMat δ d B ω e w⁻¹) := by
    intro k'
    rw [← HM.2, ← HM.2, schrodMat_smul_base δ d B ω e h2d (Heis.eta k' * w⁻¹),
      schrodMat_smul_base δ d B ω e h2d (w⁻¹ * Heis.eta k'), smul_smul, ← omegaPow_add d B ω h2d]
    congr 2
    · simp only [Heis.mul_a, Heis.inv_a, Heis.eta_a, Heis.eta_k, Heis.eta_h, Heis.inv_k, Heis.inv_h, hw,
        pair_zero_right, pair_neg_right]; abel
    · refine Heis.ext rfl ?_ ?_ <;>
        simp only [Heis.mul_h, Heis.mul_k, Heis.inv_h, Heis.inv_k, Heis.eta_h, Heis.eta_k] <;> abel

  have Cθ : ∀ h', (ε • (T * schrodMat δ d B ω e w⁻¹)) * schrodMat δ d B ω e (Heis.theta h') = schrodMat δ d B ω e (Heis.theta h') * (ε • (T * schrodMat δ d B ω e w⁻¹)) := by
    intro h'
    have hunit : thetaChar δ d B ω k (-h') * omegaPow d B ω (pair δ d k h') = 1 := by
      rw [← thetaChar_apply, thetaChar_neg_mul_self δ d B ω h2d]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    calc ε • (T * (schrodMat δ d B ω e w⁻¹ * schrodMat δ d B ω e (Heis.theta h')))
        = (ε * (thetaChar δ d B ω k (-h') * omegaPow d B ω (pair δ d k h'))) • (T * (schrodMat δ d B ω e w⁻¹ * schrodMat δ d B ω e (Heis.theta h'))) := by
          rw [hunit, mul_one]
      _ = (ε * thetaChar δ d B ω k (-h')) • (T * (omegaPow d B ω (pair δ d k h') • (schrodMat δ d B ω e w⁻¹ * schrodMat δ d B ω e (Heis.theta h')))) := by
          rw [Matrix.mul_smul, smul_smul, mul_assoc]
      _ = (ε * thetaChar δ d B ω k (-h')) • ((T * schrodMat δ d B ω e (Heis.theta h')) * schrodMat δ d B ω e w⁻¹) := by
          rw [← R1, Matrix.mul_assoc]
      _ = (ε * lam h' * thetaChar δ d B ω k (-h')) • (schrodMat δ d B ω e (Heis.theta h') * T * schrodMat δ d B ω e w⁻¹) := by
          rw [hθ, Matrix.smul_mul, smul_smul]; congr 1; ring
      _ = ε • (schrodMat δ d B ω e (Heis.theta h') * (T * schrodMat δ d B ω e w⁻¹)) := by
          rw [hεl, Matrix.mul_assoc]; congr 1
          calc thetaChar δ d B ω k h' * ε * thetaChar δ d B ω k (-h')
              = ε * (thetaChar δ d B ω k (-h') * thetaChar δ d B ω k h') := by ring
            _ = ε := by rw [thetaChar_neg_mul_self δ d B ω h2d, mul_one]

  have Cη : ∀ k', (ε • (T * schrodMat δ d B ω e w⁻¹)) * schrodMat δ d B ω e (Heis.eta k') = schrodMat δ d B ω e (Heis.eta k') * (ε • (T * schrodMat δ d B ω e w⁻¹)) := by
    intro k'
    have hunit : thetaChar δ d B ω (-h) k' * omegaPow d B ω (pair δ d k' h) = 1 := by
      rw [thetaChar_comm, ← thetaChar_apply, thetaChar_neg_mul_self δ d B ω h2d]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, R2, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, hη,
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    congr 1
    calc ε * omegaPow d B ω (pair δ d k' h) * mu k' = ε * mu k' * omegaPow d B ω (pair δ d k' h) := by ring
      _ = ε := by rw [hεm, mul_right_comm, hunit, one_mul]

  have hz : schrodMat δ d B ω e z = omegaPow d B ω z.a • (schrodMat δ d B ω e (Heis.theta z.h) * schrodMat δ d B ω e (Heis.eta z.k)) := by
    rw [← HM.2, theta_mul_eta, ← schrodMat_smul_base δ d B ω e h2d]
  generalize ε • (T * schrodMat δ d B ω e w⁻¹) = X at Cθ Cη ⊢
  rw [hz, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, Cθ, Matrix.mul_assoc, Cη, ← Matrix.mul_assoc]

end TN.ThetaNormalMatrix

open TN.ThetaNormalMatrix in
theorem solution
    {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (hδd : ∏ i, δ i = d)
    (B : Type) [CommRing B] (hd : IsUnit ((d : ℕ) : B)) (ζ ω : B) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ) {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ)
    (T : Matrix (Fin n) (Fin n) B) (hT : IsUnit T) (lam mu : LevelGroupAuxType δ → B)
    (hθ : ∀ h' : LevelGroupAuxType δ, T * schrodMat δ d B ω e (Heis.theta h') = lam h' • (schrodMat δ d B ω e (Heis.theta h') * T))
    (hη : ∀ k' : LevelGroupAuxType δ, T * schrodMat δ d B ω e (Heis.eta k') = mu k' • (schrodMat δ d B ω e (Heis.eta k') * T)) :
    ∃ (ε : LevelGroupAuxType δ × LevelGroupAuxType δ → B) (u : Bˣ), CompleteOrthogonalIdempotents ε ∧
      ∀ c : LevelGroupAuxType δ × LevelGroupAuxType δ, ε c • T = (ε c * u) • schrodMat δ d B ω e ⟨0, c.1, c.2⟩ := by
  classical
  have h2d := pow_two_d d B ω ζ hζ hω
  have HM := schrodMat_one_and_schrodMat_mul δ d B ω h2d e
  have i₀ : Fin n := e.symm 0

  have hWu : ∀ z : Heis δ d, IsUnit (schrodMat δ d B ω e z) := fun z =>
    ⟨⟨schrodMat δ d B ω e z, schrodMat δ d B ω e z⁻¹, by rw [← HM.2, mul_inv_cancel, HM.1],
      by rw [← HM.2, inv_mul_cancel, HM.1]⟩, rfl⟩

  obtain ⟨hl0, hlmul⟩ := char_of_proj_comm δ B i₀ (fun a => schrodMat δ d B ω e (Heis.theta a))
    (by
      show schrodMat δ d B ω e (Heis.theta 0) = 1
      rw [show (Heis.theta 0 : Heis δ d) = 1 from Heis.ext rfl rfl rfl, HM.1])
    (fun a b => by
      show schrodMat δ d B ω e (Heis.theta (a + b)) = schrodMat δ d B ω e (Heis.theta a) * schrodMat δ d B ω e (Heis.theta b)
      rw [← HM.2]; congr 1
      refine Heis.ext ?_ ?_ ?_ <;> simp [pair_zero_left])
    (fun a => hWu _) T hT lam hθ
  obtain ⟨hm0, hmmul⟩ := char_of_proj_comm δ B i₀ (fun a => schrodMat δ d B ω e (Heis.eta a))
    (by
      show schrodMat δ d B ω e (Heis.eta 0) = 1
      rw [show (Heis.eta 0 : Heis δ d) = 1 from Heis.ext rfl rfl rfl, HM.1])
    (fun a b => by
      show schrodMat δ d B ω e (Heis.eta (a + b)) = schrodMat δ d B ω e (Heis.eta a) * schrodMat δ d B ω e (Heis.eta b)
      rw [← HM.2]; congr 1
      refine Heis.ext ?_ ?_ ?_ <;> simp [pair_zero_right])
    (fun a => hWu _) T hT mu hη
  obtain ⟨dinv, hdinv⟩ := hd.exists_left_inv

  have Cl := completeOrthogonalIdempotents_four δ d B ω hδd ζ hζ hζu hω dinv hdinv lam hl0 hlmul
  have Cm := completeOrthogonalIdempotents_four δ d B ω hδd ζ hζ hζu hω dinv hdinv mu hm0 hmmul
  let ε : LevelGroupAuxType δ × LevelGroupAuxType δ → B := fun c => four δ d B ω dinv mu (-c.1) * four δ d B ω dinv lam c.2
  have hε : CompleteOrthogonalIdempotents ε := by
    rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
    constructor
    · intro c c' hcc'
      show four δ d B ω dinv mu (-c.1) * four δ d B ω dinv lam c.2 *
          (four δ d B ω dinv mu (-c'.1) * four δ d B ω dinv lam c'.2) = 0
      by_cases h1 : c.1 = c'.1
      · have h2 : c.2 ≠ c'.2 := fun h2 => hcc' (Prod.ext h1 h2)
        rw [mul_mul_mul_comm, Cl.ortho h2, mul_zero]
      · rw [mul_mul_mul_comm, Cm.ortho (fun h => h1 (neg_injective h)), zero_mul]
    · show ∑ c : LevelGroupAuxType δ × LevelGroupAuxType δ, four δ d B ω dinv mu (-c.1) * four δ d B ω dinv lam c.2 = 1
      rw [Fintype.sum_prod_type]
      simp only
      rw [← Finset.sum_mul_sum, Cl.complete, mul_one,
        Fintype.sum_equiv (Equiv.neg (LevelGroupAuxType δ)) (fun x => four δ d B ω dinv mu (-x)) (four δ d B ω dinv mu)
          (fun x => rfl), Cm.complete]

  have hεl : ∀ c : LevelGroupAuxType δ × LevelGroupAuxType δ, ∀ h', ε c * lam h' = thetaChar δ d B ω c.2 h' * ε c := by
    intro c h'
    have := mul_four δ d B ω h2d dinv lam hlmul c.2 h'
    show four δ d B ω dinv mu (-c.1) * four δ d B ω dinv lam c.2 * lam h' =
      thetaChar δ d B ω c.2 h' * (four δ d B ω dinv mu (-c.1) * four δ d B ω dinv lam c.2)
    calc four δ d B ω dinv mu (-c.1) * four δ d B ω dinv lam c.2 * lam h'
        = four δ d B ω dinv mu (-c.1) * (lam h' * four δ d B ω dinv lam c.2) := by ring
      _ = four δ d B ω dinv mu (-c.1) * (thetaChar δ d B ω c.2 h' * four δ d B ω dinv lam c.2) := by rw [this]
      _ = _ := by ring
  have hεm : ∀ c : LevelGroupAuxType δ × LevelGroupAuxType δ, ∀ k', ε c * mu k' = thetaChar δ d B ω (-c.1) k' * ε c := by
    intro c k'
    have := mul_four δ d B ω h2d dinv mu hmmul (-c.1) k'
    show four δ d B ω dinv mu (-c.1) * four δ d B ω dinv lam c.2 * mu k' =
      thetaChar δ d B ω (-c.1) k' * (four δ d B ω dinv mu (-c.1) * four δ d B ω dinv lam c.2)
    calc four δ d B ω dinv mu (-c.1) * four δ d B ω dinv lam c.2 * mu k'
        = (mu k' * four δ d B ω dinv mu (-c.1)) * four δ d B ω dinv lam c.2 := by ring
      _ = (thetaChar δ d B ω (-c.1) k' * four δ d B ω dinv mu (-c.1)) * four δ d B ω dinv lam c.2 := by rw [this]
      _ = _ := by ring

  have key : ∀ c : LevelGroupAuxType δ × LevelGroupAuxType δ, ∃ s : B,
      ε c • (T * schrodMat δ d B ω e (⟨0, c.1, c.2⟩ : Heis δ d)⁻¹) = s • (1 : Matrix (Fin n) (Fin n) B) :=
    fun c => exists_eq_smul_one_of_forall_mul_schrodMat_eq_schrodMat_mul δ d hδd B ζ ω hζ hζu hω e _
      (fun z => piece_comm δ d B ω e ζ hζ hω T lam mu hθ hη c.1 c.2 (ε c) (hεl c) (hεm c) z)
  choose s hs using key
  have hsW : ∀ c : LevelGroupAuxType δ × LevelGroupAuxType δ, ε c • T = s c • schrodMat δ d B ω e ⟨0, c.1, c.2⟩ := by
    intro c
    have h1 := congrArg (fun M => M * schrodMat δ d B ω e ⟨0, c.1, c.2⟩) (hs c)
    rwa [Matrix.smul_mul, Matrix.mul_assoc, ← HM.2, inv_mul_cancel, HM.1, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul] at h1

  let u : B := ∑ c, ε c * s c
  have hεu : ∀ c, ε c * u = ε c * s c := by
    intro c
    show ε c * ∑ c', ε c' * s c' = ε c * s c
    rw [Finset.mul_sum, Finset.sum_eq_single c]
    · rw [← mul_assoc, (hε.idem c).eq]
    · intro c' _ hc'
      rw [← mul_assoc, hε.ortho (Ne.symm hc'), zero_mul]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  obtain ⟨Tu, hTu⟩ := hT
  let t : LevelGroupAuxType δ × LevelGroupAuxType δ → B := fun c => (schrodMat δ d B ω e ⟨0, c.1, c.2⟩ * (↑Tu⁻¹ : Matrix (Fin n) (Fin n) B)) i₀ i₀
  have hst : ∀ c, s c * t c = ε c := by
    intro c
    have h1 : ε c • (1 : Matrix (Fin n) (Fin n) B) =
        s c • (schrodMat δ d B ω e ⟨0, c.1, c.2⟩ * (↑Tu⁻¹ : Matrix (Fin n) (Fin n) B)) := by
      rw [← Matrix.smul_mul, ← hsW, Matrix.smul_mul, ← hTu, Units.mul_inv]
    have h2 := congrFun (congrFun h1 i₀) i₀
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
    exact h2.symm
  have hu : IsUnit u := by
    refine IsUnit.of_mul_eq_one (∑ c, ε c * t c) ?_
    show (∑ c, ε c * s c) * (∑ c, ε c * t c) = 1
    rw [Finset.sum_mul_sum, ← hε.complete]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single c]
    · calc ε c * s c * (ε c * t c) = ε c * ε c * (s c * t c) := by ring
        _ = ε c := by rw [(hε.idem c).eq, hst, (hε.idem c).eq]
    · intro c' _ hc'
      calc ε c * s c * (ε c' * t c') = (ε c * ε c') * (s c * t c') := by ring
        _ = 0 := by rw [hε.ortho (Ne.symm hc'), zero_mul]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  refine ⟨ε, hu.unit, hε, fun c => ?_⟩
  rw [IsUnit.unit_spec, hεu]
  calc ε c • T = (ε c * ε c) • T := by rw [(hε.idem c).eq]
    _ = ε c • (ε c • T) := by rw [← smul_smul]
    _ = ε c • (s c • schrodMat δ d B ω e ⟨0, c.1, c.2⟩) := by rw [hsW]
    _ = (ε c * s c) • schrodMat δ d B ω e ⟨0, c.1, c.2⟩ := by rw [smul_smul]
end S_AlgebraicGeometry_ThetaLevel_exists_completeOrthogonalIdempotents_smul_eq_smul_schrodMat_of_forall_mul_schrodMat_eq_smul
end FermatProofs
end
section

set_option autoImplicit false

open scoped BigOperators
p2m_open "AlgebraicGeometry AlgebraicGeometry.ThetaLevel~exists_eq_smul_one_of_forall_mul_schrodMat_eq_schrodMat_mul"

theorem AlgebraicGeometry.ThetaLevel.exists_completeOrthogonalIdempotents_smul_eq_smul_schrodMat_of_forall_mul_schrodMat_eq_smul
    {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (hδd : ∏ i, δ i = d)
    (B : Type) [CommRing B] (hd : IsUnit ((d : ℕ) : B)) (ζ ω : B) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ) {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ)
    (T : Matrix (Fin n) (Fin n) B) (hT : IsUnit T) (lam mu : LevelGroupAuxType δ → B)
    (hθ : ∀ h' : LevelGroupAuxType δ, T * schrodMat δ d B ω e (Heis.theta h') = lam h' • (schrodMat δ d B ω e (Heis.theta h') * T))
    (hη : ∀ k' : LevelGroupAuxType δ, T * schrodMat δ d B ω e (Heis.eta k') = mu k' • (schrodMat δ d B ω e (Heis.eta k') * T)) :
    ∃ (ε : LevelGroupAuxType δ × LevelGroupAuxType δ → B) (u : Bˣ), CompleteOrthogonalIdempotents ε ∧
      ∀ c : LevelGroupAuxType δ × LevelGroupAuxType δ, ε c • T = (ε c * u) • schrodMat δ d B ω e ⟨0, c.1, c.2⟩ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ThetaLevel_exists_completeOrthogonalIdempotents_smul_eq_smul_schrodMat_of_forall_mul_schrodMat_eq_smul.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_completeOrthogonalIdempotents_forall_act_schrodingerFrame_eq
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj
attribute [-simp] AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

namespace FrameTransitionMatrix

section Dict

variable {S O V : Type*} [CommRing S] [CommRing O] [AddCommGroup V] [Module O V]
  (bs : S →+* O) {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → V)

def Φ (c : ι → S) : V := ∑ i, bs (c i) • σ i

omit [DecidableEq ι] in
theorem Φ_add (a b : ι → S) : Φ bs σ (a + b) = Φ bs σ a + Φ bs σ b := by
  simp only [Φ, Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem Φ_smul (r : S) (a : ι → S) : Φ bs σ (r • a) = bs r • Φ bs σ a := by
  simp only [Φ, Pi.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum, smul_smul]

theorem Φ_single (x : ι) (r : S) : Φ bs σ (fun y => if y = x then r else 0) = bs r • σ x := by
  simp only [Φ]
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (fun h => absurd (Finset.mem_univ x) h)]
  simp

omit [DecidableEq ι] in

theorem map_Φ (U : V → V) (hUa : ∀ v w, U (v + w) = U v + U w) (hUs : ∀ (r : S) (v : V), U (bs r • v) = bs r • U v)
    (T : Matrix ι ι S) (hT : ∀ x, U (σ x) = Φ bs σ (fun y => T y x)) (c : ι → S) :
    U (Φ bs σ c) = Φ bs σ (T.mulVec c) := by
  have hU0 : U 0 = 0 := by
    have h := hUa 0 0
    rw [add_zero] at h
    simpa using h
  let Uh : V →+ V := { toFun := U, map_zero' := hU0, map_add' := hUa }
  have hUsum : U (∑ i, bs (c i) • σ i) = ∑ i, U (bs (c i) • σ i) := map_sum Uh _ _
  simp only [Φ]
  rw [hUsum]
  simp_rw [hUs, hT, Φ, Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_smul, ← map_sum]
  congr 2
  simp only [Matrix.mulVec, dotProduct, mul_comm]

omit [Fintype ι] [DecidableEq ι] in

theorem map_linearCombination₂ (U : V → V) (hUa : ∀ v w, U (v + w) = U v + U w) (hUs : ∀ (r : S) (v : V), U (bs r • v) = bs r • U v)
    {κ : Type*} (s : Finset κ) (a : κ → S) (v : κ → V) :
    U (∑ i ∈ s, bs (a i) • v i) = ∑ i ∈ s, bs (a i) • U (v i) := by
  have hU0 : U 0 = 0 := by
    have h := hUa 0 0
    rw [add_zero] at h
    simpa using h
  let Uh : V →+ V := { toFun := U, map_zero' := hU0, map_add' := hUa }
  have : U (∑ i ∈ s, bs (a i) • v i) = ∑ i ∈ s, U (bs (a i) • v i) := map_sum Uh _ _
  rw [this]
  exact Finset.sum_congr rfl fun i _ => hUs _ _

variable (hσ : Function.Bijective (Φ bs σ))

noncomputable def mat (U : V → V) : Matrix ι ι S := fun y x => (hσ.2 (U (σ x))).choose y

omit [DecidableEq ι] in
theorem Φ_mat (U : V → V) (x : ι) : Φ bs σ (fun y => mat bs σ hσ U y x) = U (σ x) :=
  (hσ.2 (U (σ x))).choose_spec

omit [DecidableEq ι] in
theorem sum_mat_smul (U : V → V) (x : ι) : ∑ y, bs (mat bs σ hσ U y x) • σ y = U (σ x) := Φ_mat bs σ hσ U x

omit [DecidableEq ι] in
theorem mat_comp (U U' : V → V) (hUa : ∀ v w, U (v + w) = U v + U w) (hUs : ∀ (r : S) (v : V), U (bs r • v) = bs r • U v) :
    mat bs σ hσ (U ∘ U') = mat bs σ hσ U * mat bs σ hσ U' := by
  funext y x
  have h1 : Φ bs σ (fun y => mat bs σ hσ (U ∘ U') y x) = U (U' (σ x)) := Φ_mat bs σ hσ (U ∘ U') x
  have h2 : U (U' (σ x)) = Φ bs σ ((mat bs σ hσ U).mulVec fun z => mat bs σ hσ U' z x) := by
    rw [← Φ_mat bs σ hσ U' x]
    exact map_Φ bs σ U hUa hUs (mat bs σ hσ U) (fun z => (Φ_mat bs σ hσ U z).symm) _
  have := congrFun (hσ.1 (h1.trans h2)) y
  rw [this]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem mat_id : mat bs σ hσ id = 1 := by
  funext y x
  have h1 : Φ bs σ (fun y => mat bs σ hσ id y x) = σ x := Φ_mat bs σ hσ id x
  have h2 : Φ bs σ (fun y => (1 : Matrix ι ι S) y x) = σ x := by
    simp only [Matrix.one_apply]
    rw [Φ_single, map_one, one_smul]
  exact congrFun (hσ.1 (h1.trans h2.symm)) y

omit [DecidableEq ι] in

theorem mat_eq_of_cols (U : V → V) (M : Matrix ι ι S) (h : ∀ x, Φ bs σ (fun y => M y x) = U (σ x)) :
    mat bs σ hσ U = M := by
  funext y x
  exact congrFun (hσ.1 ((Φ_mat bs σ hσ U x).trans (h x).symm)) y

omit [DecidableEq ι] in

theorem mat_smul (U : V → V) (c : S) : mat bs σ hσ (fun v => bs c • U v) = c • mat bs σ hσ U := by
  funext y x
  have h1 := Φ_mat bs σ hσ (fun v => bs c • U v) x
  have h2 : Φ bs σ (fun y => (c • mat bs σ hσ U) y x) = bs c • U (σ x) := by
    rw [← Φ_mat bs σ hσ U x, ← Φ_smul]
    rfl
  exact congrFun (hσ.1 (h1.trans h2.symm)) y

omit hσ [DecidableEq ι] in

theorem Φ_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (c : κ → S) :
    Φ bs (σ ∘ e) c = Φ bs σ (fun x => c (e.symm x)) := by
  simp only [Φ, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ (fun i => by simp)

omit hσ [DecidableEq ι] in
theorem bijective_Φ_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (hσ : Function.Bijective (Φ bs σ)) :
    Function.Bijective (Φ bs (σ ∘ e)) := by
  have : Φ bs (σ ∘ e) = Φ bs σ ∘ (fun c : κ → S => fun x => c (e.symm x)) := funext fun c => Φ_comp_equiv bs σ e c
  rw [this]
  exact hσ.comp (Equiv.piCongrLeft' (fun _ => S) e).bijective

end Dict

end FrameTransitionMatrix

open FrameTransitionMatrix _root_.AlgebraicGeometry.ThetaLevel in
theorem solution
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (S : Type) [CommRing S] (hd : IsUnit ((N + 1 : ℕ) : S))
    (ζ : S) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : S) (hω : ω ^ 2 = ζ)
    (X : FramedPolarisedAbelianScheme g N n S)
    (F : SchrodingerFrame X.f X.L X.pol (𝟙 (Spec (CommRingCat.of S))) δ)
    (θ : ThetaPt X.f X.L X.pol (𝟙 (Spec (CommRingCat.of S)))) :
    ∃ (ε : ((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)) → S) (u : Sˣ),
      CompleteOrthogonalIdempotents ε ∧
      ∀ (c : ((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) (x : ((i : Fin g) → ZMod (δ i))),
        baseScalar X.f (𝟙 (Spec (CommRingCat.of S))) (ε c) • θ.act (F.σ x) =
          baseScalar X.f (𝟙 (Spec (CommRingCat.of S))) (ε c * u * ThetaLevel.thetaChar δ (N + 1) S ω c.2 x) •
            F.σ (x + c.1) := by
  classical
  have hω2 : ω ^ (2 * (N + 1)) = 1 := by rw [pow_mul, hω, hζ]
  let bs : S →+* Γ(pullback X.f (𝟙 (Spec (CommRingCat.of S))), ⊤) := baseScalarHom X.f (𝟙 (Spec (CommRingCat.of S)))
  have hbs : ∀ r : S, bs r = baseScalar X.f (𝟙 (Spec (CommRingCat.of S))) r := fun _ => rfl

  have lin : ∀ θ' : ThetaPt X.f X.L X.pol (𝟙 (Spec (CommRingCat.of S))),
      (∀ v w, θ'.act (v + w) = θ'.act v + θ'.act w) ∧ (∀ (r : S) v, θ'.act (bs r • v) = bs r • θ'.act v) :=
    fun θ' => ThetaPt.act_add_and_act_baseScalar_smul X.f X.L X.pol (𝟙 (Spec (CommRingCat.of S))) θ'

  let e : Fin (Fintype.card (LevelGroupAuxType δ)) ≃ LevelGroupAuxType δ := (Fintype.equivFin (LevelGroupAuxType δ)).symm
  have hσ : Function.Bijective (Φ bs (F.σ ∘ e)) := bijective_Φ_comp_equiv bs F.σ e F.basis

  set T : Matrix (Fin (Fintype.card (LevelGroupAuxType δ))) (Fin (Fintype.card (LevelGroupAuxType δ))) S := mat bs (F.σ ∘ e) hσ θ.act with hTdef
  have hT : ∀ j, θ.act (F.σ (e j)) = ∑ i, bs (T i j) • F.σ (e i) := fun j => (sum_mat_smul bs (F.σ ∘ e) hσ θ.act j).symm

  have hTunit : IsUnit T := by
    have hc1 : (θ.act ∘ θ⁻¹.act) = id := by
      funext s; show θ.act (θ⁻¹.act s) = s; rw [← ThetaPt.mul_act, mul_inv_cancel, ThetaPt.one_act]
    have hc2 : (θ⁻¹.act ∘ θ.act) = id := by
      funext s; show θ⁻¹.act (θ.act s) = s; rw [← ThetaPt.mul_act, inv_mul_cancel, ThetaPt.one_act]
    have h1 : T * mat bs (F.σ ∘ e) hσ θ⁻¹.act = 1 := by
      rw [hTdef, ← mat_comp bs (F.σ ∘ e) hσ _ _ (lin θ).1 (lin θ).2, hc1, mat_id]
    have h2 : mat bs (F.σ ∘ e) hσ θ⁻¹.act * T = 1 := by
      rw [hTdef, ← mat_comp bs (F.σ ∘ e) hσ _ _ (lin θ⁻¹).1 (lin θ⁻¹).2, hc2, mat_id]
    exact ⟨⟨T, _, h1, h2⟩, rfl⟩

  let χ : LevelGroupAuxType δ → AddChar (LevelGroupAuxType δ) S := fun k =>
    { toFun := thetaChar δ (N + 1) S ω k
      map_zero_eq_one' := by simp only [thetaChar, pair_zero_right, omegaPow_zero]
      map_add_eq_mul' := fun a b => by simp only [thetaChar, pair_add_right, omegaPow_add (N + 1) S ω hω2] }
  have hχ : ∀ k y, χ k y = thetaChar δ (N + 1) S ω k y := fun _ _ => rfl

  have hMθ : ∀ h' : LevelGroupAuxType δ, schrodMat δ (N + 1) S ω e (Heis.theta h') = mat bs (F.σ ∘ e) hσ (F.lift h').act := by
    intro h'
    refine (mat_eq_of_cols bs (F.σ ∘ e) hσ _ _ fun j => ?_).symm
    rw [Function.comp_apply, F.lift_act]
    simp only [Φ, schrodMat_apply, Heis.theta_h, Heis.theta_a, Heis.theta_k, pair_zero_left, add_zero, omegaPow_zero,
      Function.comp_apply]
    rw [Finset.sum_eq_single (e.symm (e j + h')) (fun i _ hi => by
      rw [if_neg (fun h => hi (by rw [← h, Equiv.symm_apply_apply])), map_zero, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [if_pos (by rw [Equiv.apply_symm_apply]), map_one, one_smul, Equiv.apply_symm_apply]
    exact congrArg F.σ (add_comm _ _)
  have hMη : ∀ k' : LevelGroupAuxType δ, schrodMat δ (N + 1) S ω e (Heis.eta k') = mat bs (F.σ ∘ e) hσ (F.dualLift (χ k')).act := by
    intro k'
    refine (mat_eq_of_cols bs (F.σ ∘ e) hσ _ _ fun j => ?_).symm
    rw [Function.comp_apply, F.dualLift_act, hχ, ← hbs]
    simp only [Φ, schrodMat_apply, Heis.eta_h, Heis.eta_a, Heis.eta_k, add_zero, zero_add, Function.comp_apply]
    rw [Finset.sum_eq_single j (fun i _ hi => by
      rw [if_neg (fun h => hi (e.injective h)), map_zero, zero_smul]) (fun h => absurd (Finset.mem_univ _) h)]
    rw [if_pos rfl]
    rfl

  have hcomθ : ∀ h' : LevelGroupAuxType δ, ∃ c : S, (θ.act ∘ (F.lift h').act) = fun s => bs c • ((F.lift h').act ∘ θ.act) s := by
    intro h'
    obtain ⟨c, hc⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_units_forall_thetaPt_act_act_eq_smul_act_act
      X.toPolarisedAbelianScheme (𝟙 (Spec (CommRingCat.of S))) θ (F.lift h')
    exact ⟨c, funext hc⟩
  have hcomη : ∀ k' : LevelGroupAuxType δ, ∃ c : S,
      (θ.act ∘ (F.dualLift (χ k')).act) = fun s => bs c • ((F.dualLift (χ k')).act ∘ θ.act) s := by
    intro k'
    obtain ⟨c, hc⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_units_forall_thetaPt_act_act_eq_smul_act_act
      X.toPolarisedAbelianScheme (𝟙 (Spec (CommRingCat.of S))) θ (F.dualLift (χ k'))
    exact ⟨c, funext hc⟩
  choose lam hlam using hcomθ
  choose mu hmu using hcomη
  have hθ : ∀ h' : LevelGroupAuxType δ, T * schrodMat δ (N + 1) S ω e (Heis.theta h') =
      lam h' • (schrodMat δ (N + 1) S ω e (Heis.theta h') * T) := by
    intro h'
    rw [hMθ, hTdef, ← mat_comp bs (F.σ ∘ e) hσ _ _ (lin θ).1 (lin θ).2,
      ← mat_comp bs (F.σ ∘ e) hσ _ _ (lin (F.lift h')).1 (lin (F.lift h')).2, hlam, mat_smul]
  have hη : ∀ k' : LevelGroupAuxType δ, T * schrodMat δ (N + 1) S ω e (Heis.eta k') =
      mu k' • (schrodMat δ (N + 1) S ω e (Heis.eta k') * T) := by
    intro k'
    rw [hMη, hTdef, ← mat_comp bs (F.σ ∘ e) hσ _ _ (lin θ).1 (lin θ).2,
      ← mat_comp bs (F.σ ∘ e) hσ _ _ (lin (F.dualLift (χ k'))).1 (lin (F.dualLift (χ k'))).2, hmu, mat_smul]

  obtain ⟨ε, u, hε, hnorm⟩ :=
    AlgebraicGeometry.ThetaLevel.exists_completeOrthogonalIdempotents_smul_eq_smul_schrodMat_of_forall_mul_schrodMat_eq_smul
      δ (N + 1) hδd S hd ζ ω hζ hζu hω e T hTunit lam mu hθ hη
  refine ⟨ε, u, hε, fun c x => ?_⟩

  have col : ∀ i, ε c * T i (e.symm x) =
      ε c * u * (if e i = x + c.1 then omegaPow (N + 1) S ω (pair δ (N + 1) c.2 x) else 0) := fun i => by
    have := congrFun (congrFun (hnorm c) i) (e.symm x)
    rw [Matrix.smul_apply, Matrix.smul_apply, schrodMat_apply, Equiv.apply_symm_apply, zero_add, smul_eq_mul,
      smul_eq_mul] at this
    exact this
  conv_lhs => rw [← e.apply_symm_apply x, hT (e.symm x), Finset.smul_sum]
  simp_rw [← hbs, smul_smul, ← map_mul, col]
  rw [Finset.sum_eq_single (e.symm (x + c.1)) (fun i _ hi => by
      rw [if_neg (fun h => hi (by rw [← h, Equiv.symm_apply_apply])), mul_zero, map_zero, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [if_pos (by rw [Equiv.apply_symm_apply]), Equiv.apply_symm_apply]
  rfl
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_completeOrthogonalIdempotents_forall_act_schrodingerFrame_eq
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Polarisation.ThetaPt.instMul AlgebraicGeometry.Polarisation.ThetaPt.instPowInt AlgebraicGeometry.Polarisation.ThetaPt.instDiv AlgebraicGeometry.Polarisation.ThetaPt.instGroup AlgebraicGeometry.Polarisation.ThetaPt.instInv AlgebraicGeometry.Polarisation.ThetaPt.instOne AlgebraicGeometry.Polarisation.PtGrp.instGroup AlgebraicGeometry.Polarisation.ThetaPt.instPowNat CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_homMk GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instAddCommGroup GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instDistribMulAction GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instInhabited GoodReductionJacobian.RelativeGroupLaw.isIso_endKerStr_schemeHomOverId TateModule.instModule TateModule.instSMul GaloisRepAdic.instAddCommGroup GaloisRepAdic.instFree GaloisRepAdic.instFinite GaloisRepAdic.instModule ResidualGaloisRep.instModule ResidualGaloisRep.instModuleFinite ResidualGaloisRep.instAddCommGroup WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instFinite TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup
attribute [-instance] TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.Polarisation.ThetaPt.mul_pt AlgebraicGeometry.Polarisation.ThetaPt.ofScalar_pt AlgebraicGeometry.Polarisation.baseScalarHom_apply AlgebraicGeometry.Polarisation.ThetaPt.ofUnit_pt AlgebraicGeometry.Polarisation.translateIso_hom AlgebraicGeometry.Polarisation.ThetaPt.inv_pt AlgebraicGeometry.Polarisation.translateIso_inv AlgebraicGeometry.Polarisation.ThetaPt.one_pt AlgebraicGeometry.Scheme.Modules.fibration.autOfIso_hom_fiber AlgebraicGeometry.Scheme.Modules.fibration.autOfIso_hom_base AlgebraicGeometry.Scheme.Modules.homothety_app AlgebraicGeometry.Polarisation.ThetaPt.ptHom_apply AlgebraicGeometry.Scheme.Modules.fibration_map_toFunctor CategoryTheory.Pseudofunctor.CoGrothendieck.homMk_base CategoryTheory.Pseudofunctor.CoGrothendieck.isoMk_hom AlgebraicGeometry.RiemannForm.thetaGroup.pt_liftOfIso AlgebraicGeometry.RiemannForm.modulePair_fiber AlgebraicGeometry.RiemannForm.pt_levelLift AlgebraicGeometry.RiemannForm.modulePair_base AlgebraicGeometry.RiemannForm.thetaGroup.pt_apply AlgebraicGeometry.RiemannForm.translationIso_hom AlgebraicGeometry.Scheme.Modules.fibration_obj CategoryTheory.Pseudofunctor.CoGrothendieck.homMk_fiber AlgebraicGeometry.RiemannForm.ofUnitPt_toUnitPt AlgebraicGeometry.RiemannForm.toUnitPt_coe AlgebraicGeometry.RiemannForm.toUnitPt_ofUnitPt AlgebraicGeometry.RiemannForm.ofUnitPt_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.ofPoint_toPoint GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_map_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.torsionByEquiv_symm_apply_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_ofPoint GoodReductionJacobian.RelativeGroupLaw.AlgPoints.torsionByEquiv_apply_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.equivPoint_symm_apply GoodReductionJacobian.RelativeGroupLaw.AlgPoints.mapPoint_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_smul_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.equivPoint_apply NeronModelInfra.schemeHomOverNpow_succ NeronModelInfra.schemeHomOverNpow_zero NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left
attribute [-simp] NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe TateModule.smul_apply TateModule.coe_mulP TateModule.proj_apply TateModule.coe_add TateModule.coe_sub WeierstrassCurve.tateModuleRepOfBasis_V TateModule.coe_zero TateModule.rep_apply WeierstrassCurve.tateModuleRep_V WeierstrassCurve.tateModuleRepOfBasis_ρ_apply GaloisRep.padicIntToRingLevel_apply TateModule.coe_neg WeierstrassCurve.tateModuleRep_ρ_apply GaloisRepAdic.mk.injEq GaloisRepAdic.mk.sizeOf_spec GaloisRepAdic.Equiv.mk.sizeOf_spec GaloisRepAdic.Equiv.mk.injEq ResidualGaloisRep.mk.sizeOf_spec ResidualGaloisRep.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq ResidualGaloisRep.Equiv.mk.sizeOf_spec ResidualGaloisRep.Equiv.mk.injEq AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc
attribute [-simp] AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans
attribute [-simp] IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_completeOrthogonalIdempotents_forall_act_schrodingerFrame_eq
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (S : Type) [CommRing S] (hd : IsUnit ((N + 1 : ℕ) : S))
    (ζ : S) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : S) (hω : ω ^ 2 = ζ)
    (X : FramedPolarisedAbelianScheme g N n S)
    (F : SchrodingerFrame X.f X.L X.pol (𝟙 (Spec (CommRingCat.of S))) δ)
    (θ : ThetaPt X.f X.L X.pol (𝟙 (Spec (CommRingCat.of S)))) :
    ∃ (ε : ((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)) → S) (u : Sˣ),
      CompleteOrthogonalIdempotents ε ∧
      ∀ (c : ((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) (x : ((i : Fin g) → ZMod (δ i))),
        baseScalar X.f (𝟙 (Spec (CommRingCat.of S))) (ε c) • θ.act (F.σ x) =
          baseScalar X.f (𝟙 (Spec (CommRingCat.of S))) (ε c * u * ThetaLevel.thetaChar δ (N + 1) S ω c.2 x) •
            F.σ (x + c.1) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_completeOrthogonalIdempotents_forall_act_schrodingerFrame_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ThetaLevel_exists_completeOrthogonalIdempotents_forall_smul_mul_schrodMat_eq_smul_schrodMat_mul

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators
open AlgebraicGeometry AlgebraicGeometry.ThetaLevel

namespace IdempotentUnitPowers

section HeisPow

variable {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d]

omit [NeZero d] in
theorem pair_nsmul_left (n : ℕ) (k h : LevelGroupAuxType δ) : pair δ d (n • k) h = n • pair δ d k h := by
  induction n with
  | zero => simp [pair_zero_left]
  | succ n ih => rw [succ_nsmul, pair_add_left, ih, succ_nsmul]

theorem pow_h (z : Heis δ d) (n : ℕ) : (z ^ n).h = n • z.h := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Heis.mul_h, ih, succ_nsmul]

theorem pow_k (z : Heis δ d) (n : ℕ) : (z ^ n).k = n • z.k := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Heis.mul_k, ih, succ_nsmul]

theorem pow_a (z : Heis δ d) (n : ℕ) : (z ^ n).a = n • z.a + (n.choose 2) • pair δ d z.k z.h := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Heis.mul_a, ih, pow_k, pair_nsmul_left, Nat.choose_succ_succ', Nat.choose_one_right, succ_nsmul,
        add_smul]
      abel

omit [NeZero d] in
theorem nsmul_eq_zero_of_prod_eq (hδd : ∏ i, δ i = d) (x : LevelGroupAuxType δ) : d • x = 0 := by
  funext i
  have hdvd : δ i ∣ d := hδd ▸ Finset.dvd_prod_of_mem δ (Finset.mem_univ i)
  rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff d (δ i)).mpr hdvd, zero_mul]

omit [NeZero d] in
theorem nsmul_pair (hδd : ∏ i, δ i = d) (k h : LevelGroupAuxType δ) : d • pair δ d k h = 0 := by
  rw [← pair_nsmul_left, nsmul_eq_zero_of_prod_eq δ d hδd, pair_zero_left]

theorem pow_d_eq_cen (hδd : ∏ i, δ i = d) (z : Heis δ d) : z ^ d = Heis.cen ((z ^ d).a) := by
  refine Heis.ext rfl ?_ ?_
  · rw [pow_h, nsmul_eq_zero_of_prod_eq δ d hδd]; rfl
  · rw [pow_k, nsmul_eq_zero_of_prod_eq δ d hδd]; rfl

theorem pow_two_d (hδd : ∏ i, δ i = d) (z : Heis δ d) : z ^ (2 * d) = 1 := by
  refine Heis.ext ?_ ?_ ?_
  · rw [pow_a, Heis.one_a, nsmul_eq_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.choose_two_right,
      show 2 * d * (2 * d - 1) / 2 = (2 * d - 1) * d by
        rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num), mul_comm],
      mul_smul, nsmul_pair δ d hδd, smul_zero]
  · rw [pow_h, Heis.one_h, mul_comm, mul_smul, nsmul_eq_zero_of_prod_eq δ d hδd]
  · rw [pow_k, Heis.one_k, mul_comm, mul_smul, nsmul_eq_zero_of_prod_eq δ d hδd]

end HeisPow

section Schrod

variable {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (R : Type) [CommRing R] (ω : R)
  {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ)

theorem schrodMat_cen (a : ZMod (2 * d)) :
    schrodMat δ d R ω e (Heis.cen a) = omegaPow d R ω a • (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j
  rw [schrodMat_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [Heis.cen_h, Heis.cen_a, Heis.cen_k, add_zero, pair_zero_left, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg (fun h => hij (e.injective h)), if_neg hij, mul_zero]

theorem schrodMat_mk (hω : ω ^ (2 * d) = 1) (a : ZMod (2 * d)) (h k : LevelGroupAuxType δ) :
    schrodMat δ d R ω e ⟨a, h, k⟩ = omegaPow d R ω a • schrodMat δ d R ω e ⟨0, h, k⟩ := by
  ext i j
  rw [Matrix.smul_apply, schrodMat_apply, schrodMat_apply, smul_eq_mul]
  dsimp only
  by_cases hij : e i = e j + h
  · rw [if_pos hij, if_pos hij, zero_add, omegaPow_add d R ω hω]
  · rw [if_neg hij, if_neg hij, mul_zero]

theorem schrodMat_pow (hω : ω ^ (2 * d) = 1) (z : Heis δ d) (m : ℕ) :
    schrodMat δ d R ω e (z ^ m) = schrodMat δ d R ω e z ^ m := by
  obtain ⟨h1, hmul⟩ := AlgebraicGeometry.ThetaLevel.schrodMat_one_and_schrodMat_mul δ d R ω hω e
  induction m with
  | zero => rw [pow_zero, pow_zero, h1]
  | succ m ih => rw [pow_succ, pow_succ, hmul, ih]

end Schrod

end IdempotentUnitPowers

namespace IdempotentRootOfUnity

variable {S : Type} [CommRing S]

theorem idem_binom {ε : S} (hε : IsIdempotentElem ε) (x y : S) (n : ℕ) :
    (ε * x + (1 - ε) * y) ^ n = ε * x ^ n + (1 - ε) * y ^ n := by
  induction n with
  | zero => ring
  | succ n ih =>
    rw [pow_succ, ih]
    have h' : ε * ε = ε := hε
    linear_combination (x ^ n * x - x ^ n * y - x * y ^ n + y ^ n * y) * h'

theorem piece_pow_congr {p x y : S} (h : p * x = p * y) (n : ℕ) : p * x ^ n = p * y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc p * x ^ (n + 1) = p * x ^ n * x := by ring
      _ = p * y ^ n * x := by rw [ih]
      _ = y ^ n * (p * x) := by ring
      _ = y ^ n * (p * y) := by rw [h]
      _ = p * y ^ (n + 1) := by ring

theorem coi_prod {I J : Type} [Fintype I] [Fintype J] {e : I → S} {f : J → S}
    (he : CompleteOrthogonalIdempotents e) (hf : CompleteOrthogonalIdempotents f) :
    CompleteOrthogonalIdempotents (fun p : I × J => e p.1 * f p.2) where
  idem p := by
    change e p.1 * f p.2 * (e p.1 * f p.2) = e p.1 * f p.2
    have h1 : e p.1 * e p.1 = e p.1 := he.idem p.1
    have h2 : f p.2 * f p.2 = f p.2 := hf.idem p.2
    calc e p.1 * f p.2 * (e p.1 * f p.2) = (e p.1 * e p.1) * (f p.2 * f p.2) := by ring
      _ = e p.1 * f p.2 := by rw [h1, h2]
  ortho := by
    intro p q hpq
    show e p.1 * f p.2 * (e q.1 * f q.2) = 0
    by_cases h : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h h2)
      have := hf.ortho h2
      calc e p.1 * f p.2 * (e q.1 * f q.2) = (e p.1 * e q.1) * (f p.2 * f q.2) := by ring
        _ = 0 := by rw [this, mul_zero]
    · have := he.ortho h
      calc e p.1 * f p.2 * (e q.1 * f q.2) = (e p.1 * e q.1) * (f p.2 * f q.2) := by ring
        _ = 0 := by rw [this, zero_mul]
  complete := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hf.complete, mul_one]
    exact he.complete

theorem completeOrthogonalIdempotents_pushforward {K I : Type} [Fintype K] [Fintype I] [DecidableEq I] {κ : K → S}
    (hκ : CompleteOrthogonalIdempotents κ) (j : K → I) :
    CompleteOrthogonalIdempotents (fun i : I => ∑ k, if j k = i then κ k else 0) where
  idem i := by
    change (∑ k, if j k = i then κ k else 0) * (∑ k, if j k = i then κ k else 0) = ∑ k, if j k = i then κ k else 0
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k (fun k' _ hk' => ?_) (fun h => absurd (Finset.mem_univ k) h)]
    · split_ifs with h
      · exact hκ.idem k
      · rw [mul_zero]
    · split_ifs with h1 h2
      · exact hκ.ortho (Ne.symm hk')
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [mul_zero]
  ortho := by
    intro i i' hii'
    show (∑ k, if j k = i then κ k else 0) * (∑ k, if j k = i' then κ k else 0) = 0
    rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun k' _ => ?_
    split_ifs with h1 h2
    · have hkk' : k ≠ k' := fun hkk' => hii' (h1 ▸ h2 ▸ (congrArg j hkk'))
      exact hκ.ortho hkk'
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [mul_zero]
  complete := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact hκ.complete

theorem finish (N : ℕ) (ω : S) (hω2d : ω ^ (2 * (N + 1)) = 1) (ε u : S)
    {K : Type} [Fintype K] (κ : K → S) (hκ : CompleteOrthogonalIdempotents κ) (j : K → ℕ)
    (hj : ∀ k, ε * κ k * u = ε * κ k * ω ^ (j k)) :
    ∃ F : ZMod (2 * (N + 1)) → S, CompleteOrthogonalIdempotents F ∧
      ∀ a : ZMod (2 * (N + 1)), ε * F a * u = ε * F a * ω ^ a.val := by
  classical
  refine ⟨fun a => ∑ k, if (j k : ZMod (2 * (N + 1))) = a then κ k else 0,
    completeOrthogonalIdempotents_pushforward hκ (fun k => (j k : ZMod (2 * (N + 1)))), fun a => ?_⟩
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [hj k]
    have hmod : ω ^ (j k) = ω ^ (j k % (2 * (N + 1))) := by
      conv_lhs => rw [← Nat.mod_add_div (j k) (2 * (N + 1)), pow_add, pow_mul, hω2d, one_pow, mul_one]
    rw [hmod, ← h, ZMod.val_natCast]
  · simp

end IdempotentRootOfUnity

namespace IdempotentRootOfUnity

variable {S : Type} [CommRing S]

theorem omega_pow_eq_neg_one (N : ℕ) (ζ : S) (hζ : ζ ^ (N + 1) = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j)) (ω : S) (hω : ω ^ 2 = ζ)
    (r : ℕ) (hr : N + 1 = 2 * r) : ω ^ (N + 1) = -1 := by
  have hr0 : 0 < r := by omega
  have hrl : r < N + 1 := by omega
  have hunit := hζu r hr0 hrl
  have hzero : (1 - ζ ^ r) * (1 + ζ ^ r) = 0 := by
    have : (1 - ζ ^ r) * (1 + ζ ^ r) = 1 - ζ ^ (2 * r) := by ring
    rw [this, ← hr, hζ, sub_self]
  have h1 : 1 + ζ ^ r = 0 := (hunit.mul_right_eq_zero).mp hzero
  calc ω ^ (N + 1) = (ω ^ 2) ^ r := by rw [← pow_mul, hr]
    _ = ζ ^ r := by rw [hω]
    _ = -1 := by linear_combination h1

theorem unit_loc (S : Type) [CommRing S] (N : ℕ) (hd : IsUnit ((N + 1 : ℕ) : S))
    (ζ : S) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : S) (hω : ω ^ 2 = ζ)
    (ε : S) (hε : IsIdempotentElem ε) (u : S)
    (h2 : ε * u ^ (2 * (N + 1)) = ε) (m : ℕ) (h1 : ε * u ^ (N + 1) = ε * ω ^ m) :
    ∃ F : ZMod (2 * (N + 1)) → S, CompleteOrthogonalIdempotents F ∧
      ∀ a : ZMod (2 * (N + 1)), ε * F a * u = ε * F a * ω ^ a.val := by
  classical
  have hεε : ε * ε = ε := hε
  have hω2d : ω ^ (2 * (N + 1)) = 1 := by rw [pow_mul, hω, hζ]

  set v : S := ε * u ^ 2 + (1 - ε) * 1 with hv
  have hvd : v ^ (N + 1) = 1 := by
    rw [hv, idem_binom hε, one_pow, mul_one, ← pow_mul, h2]; ring
  obtain ⟨e, he, hue⟩ :=
    exists_completeOrthogonalIdempotents_mul_eq_pow_mul_of_pow_eq_one_of_forall_isUnit_one_sub_pow S N hd ζ hζ hζu v hvd

  have hsq : ∀ k : Fin (N + 1), ε * e k * u ^ 2 = ε * e k * ζ ^ (k : ℕ) := fun k => by
    have := hue k
    have hεv : ε * v = ε * u ^ 2 := by rw [hv]; linear_combination (u ^ 2 - 1) * hεε
    calc ε * e k * u ^ 2 = (ε * u ^ 2) * e k := by ring
      _ = ε * (v * e k) := by rw [← hεv]; ring
      _ = ε * (ζ ^ (k : ℕ) * e k) := by rw [this]
      _ = ε * e k * ζ ^ (k : ℕ) := by ring
  rcases Nat.even_or_odd (N + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
  ·
    have hr2 : N + 1 = 2 * r := by omega
    have hneg : ω ^ (N + 1) = -1 := omega_pow_eq_neg_one N ζ hζ hζu ω hω r hr2
    have h2u : IsUnit ((1 + 1 : ℕ) : S) := by
      have : ((N + 1 : ℕ) : S) = ((1 + 1 : ℕ) : S) * (r : S) := by rw [hr2]; push_cast; ring
      exact isUnit_of_mul_isUnit_left (this ▸ hd)

    set w : S := ∑ k : Fin (N + 1), e k * ω ^ (2 * (N + 1) - (k : ℕ)) with hw
    have hew : ∀ k : Fin (N + 1), e k * w = e k * ω ^ (2 * (N + 1) - (k : ℕ)) := fun k => by
      rw [hw, Finset.mul_sum]
      rw [Finset.sum_eq_single k (fun k' _ hk' => by rw [← mul_assoc, he.ortho (Ne.symm hk'), zero_mul])
        (fun h => absurd (Finset.mem_univ k) h)]
      rw [← mul_assoc, he.idem k]
    have hεuw : ε * (u * w) ^ 2 = ε := by
      have : ε * (u * w) ^ 2 = ∑ k : Fin (N + 1), ε * e k * (u * w) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, he.complete, mul_one]
      rw [this]
      conv_rhs => rw [← mul_one ε, ← he.complete, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (k : ℕ) ≤ 2 * (N + 1) := by omega
      calc ε * e k * (u * w) ^ 2 = (ε * e k * u ^ 2) * (e k * w) * w := by
              have := he.idem k; rw [IsIdempotentElem] at this
              linear_combination (-(ε * u ^ 2 * w * w)) * this
        _ = (ε * e k * ζ ^ (k : ℕ)) * (e k * ω ^ (2 * (N + 1) - (k : ℕ))) * w := by rw [hsq k, hew k]
        _ = ε * ζ ^ (k : ℕ) * ω ^ (2 * (N + 1) - (k : ℕ)) * (e k * w) := by
              have := he.idem k; rw [IsIdempotentElem] at this
              linear_combination (ε * ζ ^ (k : ℕ) * ω ^ (2 * (N + 1) - (k : ℕ)) * w) * this
        _ = ε * e k * (ζ ^ (k : ℕ) * (ω ^ (2 * (N + 1) - (k : ℕ))) ^ 2) := by rw [hew k]; ring
        _ = ε * e k := by
              have : ζ ^ (k : ℕ) * (ω ^ (2 * (N + 1) - (k : ℕ))) ^ 2 = 1 := by
                rw [← hω, ← pow_mul, ← pow_mul, ← pow_add,
                  show 2 * (k : ℕ) + (2 * (N + 1) - (k : ℕ)) * 2 = 2 * (N + 1) + 2 * (N + 1) by omega,
                  pow_add, hω2d, one_mul]
              rw [this, mul_one]

    set s : S := ε * (u * w) + (1 - ε) * 1 with hs
    have hs2 : s ^ (1 + 1) = 1 := by
      rw [hs, idem_binom hε, one_pow, mul_one, hεuw]; ring
    obtain ⟨f, hf, hsf⟩ :=
      exists_completeOrthogonalIdempotents_mul_eq_pow_mul_of_pow_eq_one_of_forall_isUnit_one_sub_pow S 1 h2u (-1)
        (by norm_num) (fun j hj hj' => by
          obtain rfl : j = 1 := by omega
          have : (1 : S) - (-1) ^ 1 = ((1 + 1 : ℕ) : S) := by push_cast; ring
          rw [this]; exact h2u) s hs2
    have hεs : ε * s = ε * (u * w) := by rw [hs]; linear_combination (u * w - 1) * hεε

    refine finish N ω hω2d ε u (fun p : Fin (N + 1) × Fin (1 + 1) => e p.1 * f p.2) (coi_prod he hf)
      (fun p => (N + 1) * (p.2 : ℕ) + (p.1 : ℕ)) fun p => ?_
    obtain ⟨k, b⟩ := p
    have hk : (k : ℕ) ≤ 2 * (N + 1) := by omega

    have hb : ε * f b * (u * w) = ε * f b * (-1) ^ (b : ℕ) := by
      calc ε * f b * (u * w) = (ε * s) * f b := by rw [hεs]; ring
        _ = ε * (s * f b) := by ring
        _ = ε * ((-1) ^ (b : ℕ) * f b) := by rw [hsf b]
        _ = ε * f b * (-1) ^ (b : ℕ) := by ring
    show ε * (e k * f b) * u = ε * (e k * f b) * ω ^ ((N + 1) * (b : ℕ) + (k : ℕ))
    calc ε * (e k * f b) * u = ε * (e k * f b) * u * (ω ^ (2 * (N + 1) - (k : ℕ)) * ω ^ (k : ℕ)) := by
            rw [← pow_add, show 2 * (N + 1) - (k : ℕ) + (k : ℕ) = 2 * (N + 1) by omega, hω2d, mul_one]
      _ = (ε * f b * (u * (e k * ω ^ (2 * (N + 1) - (k : ℕ))))) * ω ^ (k : ℕ) := by ring
      _ = (ε * f b * (u * (e k * w))) * ω ^ (k : ℕ) := by rw [hew k]
      _ = (ε * f b * (u * w)) * e k * ω ^ (k : ℕ) := by ring
      _ = (ε * f b * (-1) ^ (b : ℕ)) * e k * ω ^ (k : ℕ) := by rw [hb]
      _ = ε * (e k * f b) * ((ω ^ (N + 1)) ^ (b : ℕ) * ω ^ (k : ℕ)) := by rw [hneg]; ring
      _ = ε * (e k * f b) * ω ^ ((N + 1) * (b : ℕ) + (k : ℕ)) := by rw [← pow_mul, ← pow_add]
  ·
    refine finish N ω hω2d ε u (fun p : Fin (N + 1) × Fin 1 => e p.1 * (1 : Fin 1 → S) p.2)
      (coi_prod he ⟨⟨fun _ => by simp [IsIdempotentElem], fun i j h => absurd (Subsingleton.elim i j) h⟩, by simp⟩)
      (fun p => 2 * (p.1 : ℕ) * (r + 1) + m) fun p => ?_
    obtain ⟨k, b⟩ := p
    show ε * (e k * (1 : Fin 1 → S) b) * u = ε * (e k * (1 : Fin 1 → S) b) * ω ^ (2 * (k : ℕ) * (r + 1) + m)
    simp only [Pi.one_apply, mul_one]
    have hpow : ε * e k * (u ^ 2) ^ (r + 1) = ε * e k * (ζ ^ (k : ℕ)) ^ (r + 1) := piece_pow_congr (hsq k) (r + 1)
    calc ε * e k * u = ε * e k * u * (ε * u ^ (2 * (N + 1))) := by
            rw [h2]; linear_combination (-(e k * u)) * hεε
      _ = ε * (ε * e k * (u ^ 2) ^ (r + 1)) * u ^ (N + 1) := by
            rw [← pow_mul, show 2 * (r + 1) = (N + 1) + 1 by omega]; ring
      _ = ε * (ε * e k * (ζ ^ (k : ℕ)) ^ (r + 1)) * u ^ (N + 1) := by rw [hpow]
      _ = (ε * u ^ (N + 1)) * e k * (ζ ^ (k : ℕ)) ^ (r + 1) := by linear_combination (e k * (ζ ^ (k:ℕ)) ^ (r+1) * u ^ (N+1)) * hεε
      _ = (ε * ω ^ m) * e k * (ζ ^ (k : ℕ)) ^ (r + 1) := by rw [h1]
      _ = ε * e k * ω ^ (2 * (k : ℕ) * (r + 1) + m) := by rw [← hω, ← pow_mul, ← pow_mul, pow_add]; ring

end IdempotentRootOfUnity

namespace IdempotentUnitPowers

section COI

variable {S : Type} [CommRing S]

theorem completeOrthogonalIdempotents_of_ortho_of_sum {ι : Type} [Fintype ι] (f : ι → S) (horth : ∀ i j, i ≠ j → f i * f j = 0) (hsum : ∑ i, f i = 1) :
    CompleteOrthogonalIdempotents f :=
  CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨fun _ _ h => horth _ _ h, hsum⟩

theorem completeOrthogonalIdempotents_prod_mul {C A : Type} [Fintype C] [Fintype A] [DecidableEq C] [DecidableEq A]
    (E : C → S) (hE : CompleteOrthogonalIdempotents E) (F : C → A → S)
    (hF : ∀ c, CompleteOrthogonalIdempotents (F c)) :
    CompleteOrthogonalIdempotents (fun i : C × A => E i.1 * F i.1 i.2) := by
  refine completeOrthogonalIdempotents_of_ortho_of_sum _ ?_ ?_
  · rintro ⟨c, a⟩ ⟨c', a'⟩ hne
    by_cases hc : c = c'
    · subst hc
      have ha : a ≠ a' := fun h => hne (by rw [h])
      calc E c * F c a * (E c * F c a') = E c * E c * (F c a * F c a') := by ring
        _ = 0 := by rw [(hF c).ortho ha, mul_zero]
    · calc E c * F c a * (E c' * F c' a') = E c * E c' * (F c a * F c' a') := by ring
        _ = 0 := by rw [hE.ortho hc, zero_mul]
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (hF _).complete, mul_one]
    exact hE.complete

theorem completeOrthogonalIdempotents_pi {Z ι : Type} [Fintype Z] [DecidableEq Z] [Fintype ι] [DecidableEq ι]
    (G : Z → ι → S) (hG : ∀ z, CompleteOrthogonalIdempotents (G z)) :
    CompleteOrthogonalIdempotents (fun q : Z → ι => ∏ z, G z (q z)) := by
  refine completeOrthogonalIdempotents_of_ortho_of_sum _ ?_ ?_
  · intro q q' hne
    obtain ⟨z₀, hz₀⟩ : ∃ z, q z ≠ q' z := Function.ne_iff.mp hne
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_zero (Finset.mem_univ z₀) ((hG z₀).ortho hz₀)
  · have h := Finset.prod_univ_sum (fun _ : Z => (Finset.univ : Finset ι)) (fun z i => G z i)
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    simp_rw [(hG _).complete]
    exact Finset.prod_const_one

theorem completeOrthogonalIdempotents_comp_equiv_symm {Q : Type} [Fintype Q] {m : ℕ} (eq : Q ≃ Fin m) (ε : Q → S)
    (hε : CompleteOrthogonalIdempotents ε) :
    CompleteOrthogonalIdempotents (fun p : Fin m => ε (eq.symm p)) := by
  refine completeOrthogonalIdempotents_of_ortho_of_sum _ ?_ ?_
  · intro p p' hne
    exact hε.ortho (fun h => hne (eq.symm.injective h))
  · rw [Equiv.sum_comp eq.symm ε]
    exact hε.complete

theorem pi_mul_factor {Z ι : Type} [Fintype Z] [DecidableEq Z] [Fintype ι] (G : Z → ι → S)
    (hG : ∀ z, CompleteOrthogonalIdempotents (G z)) (q : Z → ι) (z : Z) :
    (∏ z', G z' (q z')) * G z (q z) = ∏ z', G z' (q z') := by
  rw [← Finset.mul_prod_erase Finset.univ (fun z' => G z' (q z')) (Finset.mem_univ z), mul_right_comm,
    ((hG z).idem (q z)).eq]

theorem isolate {n : ℕ} {C : Type} [Fintype C] [DecidableEq C] (ε : C → S) (hε : CompleteOrthogonalIdempotents ε)
    (u : S) (M : C → Matrix (Fin n) (Fin n) S) (T X : Matrix (Fin n) (Fin n) S)
    (h : X = (∑ c, ε c • (u • M c)) * T) (c₀ : C) :
    ε c₀ • X = ε c₀ • (u • M c₀ * T) := by
  rw [h, Finset.sum_mul, Finset.smul_sum, Fintype.sum_eq_single c₀]
  · rw [smul_mul_assoc, smul_smul, ((hε.idem c₀)).eq, smul_mul_assoc]
  · intro c hc
    rw [smul_mul_assoc, smul_smul, hε.ortho (Ne.symm hc), zero_smul]

theorem conj_pow {n : ℕ} (ε : S) (hε : IsIdempotentElem ε) (u : S) (T M M₀ : Matrix (Fin n) (Fin n) S)
    (h : ε • (T * M) = ε • (u • M₀ * T)) (m : ℕ) :
    ε • (T * M ^ m) = ε • (u ^ m • (M₀ ^ m * T)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have key : u ^ m • (M₀ ^ m * (ε • (T * M))) = u ^ m • (M₀ ^ m * (ε • (u • M₀ * T))) := by rw [h]
    have lhs : ε • (T * M ^ (m + 1)) = u ^ m • (M₀ ^ m * (ε • (T * M))) := by
      rw [pow_succ, ← Matrix.mul_assoc, ← smul_mul_assoc, ih]
      simp only [smul_mul_assoc, Matrix.mul_smul, Matrix.mul_assoc, smul_smul]
      congr 1
      ring
    have rhs : u ^ m • (M₀ ^ m * (ε • (u • M₀ * T))) = ε • (u ^ (m + 1) • (M₀ ^ (m + 1) * T)) := by
      simp only [smul_mul_assoc, Matrix.mul_smul, ← Matrix.mul_assoc, smul_smul, pow_succ]
      congr 1
      ring
    rw [lhs, key, rhs]

theorem scalar_of_smul_one {n : ℕ} (a b : S) (h : a • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) S) = b • 1) : a = b := by
  have := congrFun (congrFun h 0) 0
  simpa using this

theorem idem_mix_pow (ε : S) (hε : IsIdempotentElem ε) (x y : S) (n : ℕ) :
    (ε * x + (1 - ε) * y) ^ n = ε * x ^ n + (1 - ε) * y ^ n := by
  have h1 : ε * ε = ε := hε.eq
  have h2 : ε * (1 - ε) = 0 := by rw [mul_sub, mul_one, h1, sub_self]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    have : (1 - ε) * (1 - ε) = 1 - ε := by
      have := hε.one_sub; exact this.eq
    calc (ε * x ^ n + (1 - ε) * y ^ n) * (ε * x + (1 - ε) * y)
        = ε * ε * (x ^ n * x) + ε * (1 - ε) * (x ^ n * y + y ^ n * x) + (1 - ε) * (1 - ε) * (y ^ n * y) := by ring
      _ = ε * x ^ (n + 1) + (1 - ε) * y ^ (n + 1) := by rw [h1, h2, this, pow_succ, pow_succ]; ring

end COI

section UnitLoc

private theorem _root_.IdempotentUnitPowers.unit_loc (S : Type) [CommRing S] (N : ℕ) (hd : IsUnit ((N + 1 : ℕ) : S))
    (ζ : S) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : S) (hω : ω ^ 2 = ζ)
    (ε : S) (hε : IsIdempotentElem ε) (u : S)
    (h2 : ε * u ^ (2 * (N + 1)) = ε) (m : ℕ) (h1 : ε * u ^ (N + 1) = ε * ω ^ m) :
    ∃ F : ZMod (2 * (N + 1)) → S, CompleteOrthogonalIdempotents F ∧
      ∀ a : ZMod (2 * (N + 1)), ε * F a * u = ε * F a * ω ^ a.val :=
  IdempotentRootOfUnity.unit_loc S N hd ζ hζ hζu ω hω ε hε u h2 m h1

p2m_export "IdempotentUnitPowers" "unit_loc"
end UnitLoc

end IdempotentUnitPowers

open IdempotentUnitPowers in
theorem solution
    {g : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (N : ℕ) (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    {S : Type} [CommRing S] (φB : B →+* S)
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) S) (hT : IsUnit T)
    (hmono : ∀ z : Heis δ (N + 1), ∃ (ε : ((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)) → S) (u : Sˣ),
      CompleteOrthogonalIdempotents ε ∧
        T * schrodMat δ (N + 1) S (φB ω) e z =
          (∑ c, ε c • ((u : S) • schrodMat δ (N + 1) S (φB ω) e ⟨0, c.1, c.2⟩)) * T) :
    ∃ (m : ℕ) (ε : Fin m → S) (w : Fin m → Heis δ (N + 1) → Heis δ (N + 1)),
      CompleteOrthogonalIdempotents ε ∧
      ∀ (p : Fin m) (z : Heis δ (N + 1)),
        ε p • (T * schrodMat δ (N + 1) S (φB ω) e z) = ε p • (schrodMat δ (N + 1) S (φB ω) e (w p z) * T) := by
  classical

  set ω' : S := φB ω with hω'
  set ζ' : S := φB ζ with hζ'
  have hζ' : ζ' ^ (N + 1) = 1 := by rw [hζ', ← map_pow, hζ, map_one]
  have hζu' : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ' ^ j) := by
    intro j hj hj'
    have := (hζu j hj hj').map φB
    simpa [hζ'] using this
  have hω'2 : ω' ^ 2 = ζ' := by rw [hω', ← map_pow, hω]
  have hd' : IsUnit ((N + 1 : ℕ) : S) := by have := hd.map φB; rwa [map_natCast] at this
  have hω2d : ω' ^ (2 * (N + 1)) = 1 := by rw [pow_mul, hω'2, hζ']
  let ϑ : Heis δ (N + 1) → Matrix (Fin (N + 1)) (Fin (N + 1)) S := schrodMat δ (N + 1) S ω' e
  obtain ⟨Ti, hTi⟩ := hT.exists_right_inv

  choose E U hEU using hmono
  have hE : ∀ z, CompleteOrthogonalIdempotents (E z) := fun z => (hEU z).1

  have hiso : ∀ (z : Heis δ (N + 1)) (c : LevelGroupAuxType δ × LevelGroupAuxType δ),
      E z c • (T * ϑ z) = E z c • ((U z : S) • ϑ ⟨0, c.1, c.2⟩ * T) := by
    intro z c
    exact isolate (E z) (hE z) (U z : S) (fun c => ϑ ⟨0, c.1, c.2⟩) T _ (hEU z).2 c

  have hscal : ∀ (z : Heis δ (N + 1)) (c : LevelGroupAuxType δ × LevelGroupAuxType δ),
      E z c * (U z : S) ^ (2 * (N + 1)) = E z c ∧
      ∃ m : ℕ, E z c * (U z : S) ^ (N + 1) = E z c * ω' ^ m := by
    intro z c
    have hεi : IsIdempotentElem (E z c) := (hE z).idem c
    have hpow := conj_pow (E z c) hεi (U z : S) T (ϑ z) (ϑ ⟨0, c.1, c.2⟩) (hiso z c)
    constructor
    · have h := hpow (2 * (N + 1))
      rw [← schrodMat_pow δ (N + 1) S ω' e hω2d, ← schrodMat_pow δ (N + 1) S ω' e hω2d, pow_two_d δ (N + 1) hδd,
        pow_two_d δ (N + 1) hδd, (schrodMat_one_and_schrodMat_mul δ (N + 1) S ω' hω2d e).1, Matrix.mul_one,
        Matrix.one_mul] at h

      have h' := congrArg (· * Ti) h
      simp only [smul_mul_assoc, hTi, smul_smul] at h'
      exact (scalar_of_smul_one _ _ h').symm
    · have h := hpow (N + 1)
      rw [← schrodMat_pow δ (N + 1) S ω' e hω2d, ← schrodMat_pow δ (N + 1) S ω' e hω2d, pow_d_eq_cen δ (N + 1) hδd z,
        pow_d_eq_cen δ (N + 1) hδd ⟨0, c.1, c.2⟩, schrodMat_cen, schrodMat_cen] at h
      set A := ((z ^ (N + 1)).a : ZMod (2 * (N + 1))) with hA
      set A' := (((⟨0, c.1, c.2⟩ : Heis δ (N + 1)) ^ (N + 1)).a : ZMod (2 * (N + 1))) with hA'

      rw [Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc, Matrix.one_mul, smul_smul, smul_smul] at h
      have h' := congrArg (· * Ti) h
      simp only [smul_mul_assoc, hTi, smul_smul] at h'
      have h'' := scalar_of_smul_one _ _ h'

      refine ⟨A.val + (2 * (N + 1) - A'.val), ?_⟩
      have hle : A'.val ≤ 2 * (N + 1) := (ZMod.val_lt A').le
      have hcomp : ω' ^ A'.val * ω' ^ (2 * (N + 1) - A'.val) = 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hle, hω2d]
      simp only [omegaPow] at h''
      rw [pow_add]
      linear_combination (-(ω' ^ (2 * (N + 1) - A'.val))) * h'' + (-(E z c * (U z : S) ^ (N + 1))) * hcomp

  choose mzc hmzc using fun z c => (hscal z c).2
  have hF := fun z c => unit_loc S N hd' ζ' hζ' hζu' ω' hω'2 (E z c) ((hE z).idem c) (U z : S) (hscal z c).1 (mzc z c)
    (hmzc z c)
  choose F hF' using hF
  have hFcoi : ∀ z c, CompleteOrthogonalIdempotents (F z c) := fun z c => (hF' z c).1
  have hFu : ∀ z c a, E z c * F z c a * (U z : S) = E z c * F z c a * ω' ^ a.val := fun z c a => (hF' z c).2 a

  have exists_opens_agree_mem : ∀ (z : Heis δ (N + 1)) (c : LevelGroupAuxType δ × LevelGroupAuxType δ) (a : ZMod (2 * (N + 1))),
      (E z c * F z c a) • (T * ϑ z) = (E z c * F z c a) • (ϑ ⟨a, c.1, c.2⟩ * T) := by
    intro z c a
    calc (E z c * F z c a) • (T * ϑ z) = F z c a • (E z c • (T * ϑ z)) := by rw [mul_comm, smul_smul]
      _ = F z c a • (E z c • ((U z : S) • ϑ ⟨0, c.1, c.2⟩ * T)) := by rw [hiso]
      _ = (E z c * F z c a * (U z : S)) • (ϑ ⟨0, c.1, c.2⟩ * T) := by
          rw [smul_mul_assoc, smul_smul, smul_smul]; congr 1; ring
      _ = (E z c * F z c a * ω' ^ a.val) • (ϑ ⟨0, c.1, c.2⟩ * T) := by rw [hFu]
      _ = (E z c * F z c a) • (ϑ ⟨a, c.1, c.2⟩ * T) := by
          rw [show ϑ ⟨a, c.1, c.2⟩ = omegaPow (N + 1) S ω' a • ϑ ⟨0, c.1, c.2⟩ from
            schrodMat_mk δ (N + 1) S ω' e hω2d a c.1 c.2, smul_mul_assoc, smul_smul]
          rfl

  let G : Heis δ (N + 1) → (LevelGroupAuxType δ × LevelGroupAuxType δ) × ZMod (2 * (N + 1)) → S := fun z i => E z i.1 * F z i.1 i.2
  have hG : ∀ z, CompleteOrthogonalIdempotents (G z) := fun z => completeOrthogonalIdempotents_prod_mul (E z) (hE z) (F z) (hFcoi z)
  let Q := Heis δ (N + 1) → (LevelGroupAuxType δ × LevelGroupAuxType δ) × ZMod (2 * (N + 1))
  let εQ : Q → S := fun q => ∏ z, G z (q z)
  have hεQ : CompleteOrthogonalIdempotents εQ := completeOrthogonalIdempotents_pi G hG
  let wQ : Q → Heis δ (N + 1) → Heis δ (N + 1) := fun q z => ⟨(q z).2, (q z).1.1, (q z).1.2⟩
  have hmain : ∀ (q : Q) (z : Heis δ (N + 1)), εQ q • (T * ϑ z) = εQ q • (ϑ (wQ q z) * T) := by
    intro q z
    have hfac : εQ q * (E z (q z).1 * F z (q z).1 (q z).2) = εQ q := pi_mul_factor G hG q z
    have := congrArg (εQ q • ·) (exists_opens_agree_mem z (q z).1 (q z).2)
    simp only [smul_smul] at this
    rw [hfac] at this
    exact this

  let eq := Fintype.equivFin Q
  refine ⟨Fintype.card Q, fun p => εQ (eq.symm p), fun p => wQ (eq.symm p), completeOrthogonalIdempotents_comp_equiv_symm eq εQ hεQ, fun p z => ?_⟩
  exact hmain (eq.symm p) z
end S_AlgebraicGeometry_ThetaLevel_exists_completeOrthogonalIdempotents_forall_smul_mul_schrodMat_eq_smul_schrodMat_mul
end FermatProofs
end
section

set_option autoImplicit false

open scoped BigOperators
p2m_open "AlgebraicGeometry AlgebraicGeometry.ThetaLevel~schrodMat_one_and_schrodMat_mul"

theorem AlgebraicGeometry.ThetaLevel.exists_completeOrthogonalIdempotents_forall_smul_mul_schrodMat_eq_smul_schrodMat_mul
    {g : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (N : ℕ) (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    {S : Type} [CommRing S] (φB : B →+* S)
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) S) (hT : IsUnit T)
    (hmono : ∀ z : Heis δ (N + 1), ∃ (ε : ((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)) → S) (u : Sˣ),
      CompleteOrthogonalIdempotents ε ∧
        T * schrodMat δ (N + 1) S (φB ω) e z =
          (∑ c, ε c • ((u : S) • schrodMat δ (N + 1) S (φB ω) e ⟨0, c.1, c.2⟩)) * T) :
    ∃ (m : ℕ) (ε : Fin m → S) (w : Fin m → Heis δ (N + 1) → Heis δ (N + 1)),
      CompleteOrthogonalIdempotents ε ∧
      ∀ (p : Fin m) (z : Heis δ (N + 1)),
        ε p • (T * schrodMat δ (N + 1) S (φB ω) e z) = ε p • (schrodMat δ (N + 1) S (φB ω) e (w p z) * T) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ThetaLevel_exists_completeOrthogonalIdempotents_forall_smul_mul_schrodMat_eq_smul_schrodMat_mul.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ThetaLevel_exists_gam_forall_smul_mul_schrodMat_eq_of_forall_smul_mul_schrodMat_eq

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open AlgebraicGeometry AlgebraicGeometry.ThetaLevel

namespace SchrodingerRepresentation
namespace HeisenbergAutomorphismExistence

section Basic

variable {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] {S : Type} [CommRing S] (ω : S)
  {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ)

theorem schrodMat_cen (a : ZMod (2 * d)) :
    schrodMat δ d S ω e (Heis.cen a) = omegaPow d S ω a • (1 : Matrix (Fin n) (Fin n) S) := by
  ext i j
  rw [schrodMat_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Heis.cen_h, Heis.cen_a, Heis.cen_k, add_zero, pair_zero_left, EmbeddingLike.apply_eq_iff_eq]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij, Matrix.one_apply_ne hij, mul_zero]

theorem schrodMat_entry (z : Heis δ d) (y : LevelGroupAuxType δ) :
    schrodMat δ d S ω e z (e.symm (y + z.h)) (e.symm y) = omegaPow d S ω (z.a + pair δ d z.k y) := by
  rw [schrodMat_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, if_pos rfl]

theorem schrodMat_entry_ne (z : Heis δ d) (y h' : LevelGroupAuxType δ) (hh : h' ≠ z.h) :
    schrodMat δ d S ω e z (e.symm (y + h')) (e.symm y) = 0 := by
  rw [schrodMat_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, if_neg]
  exact fun h0 => hh (add_left_cancel h0)

theorem exists_isUnit_one_sub_omegaPow_pair (hδd : ∏ i, δ i = d) (ζ : S) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ) (x : LevelGroupAuxType δ) (hx : x ≠ 0) :
    ∃ k : LevelGroupAuxType δ, IsUnit (1 - omegaPow d S ω (pair δ d k x)) := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (funext hcon)
  refine ⟨Pi.single i₀ 1, ?_⟩
  have hdvd : δ i₀ ∣ d := hδd ▸ Finset.dvd_prod_of_mem δ (Finset.mem_univ i₀)
  have hdvd2 : δ i₀ ∣ 2 * d := Dvd.dvd.mul_left hdvd 2
  have hpair : pair δ d (Pi.single i₀ 1) x = iota δ d i₀ (x i₀) := by
    rw [pair, Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  obtain ⟨m, hm⟩ := hdvd
  set v : ℕ := (x i₀).val with hv
  have hvpos : 0 < v := by
    rw [hv, Nat.pos_iff_ne_zero]; exact fun h0 => hi₀ ((ZMod.val_eq_zero _).mp h0)
  have hvlt : v < δ i₀ := ZMod.val_lt _
  have hcast : (x i₀ : ZMod (δ i₀)) = ((v : ℕ) : ZMod (δ i₀)) := by rw [hv, ZMod.natCast_zmod_val]
  have hq : 2 * d / δ i₀ = 2 * m := by
    rw [hm, show 2 * (δ i₀ * m) = (2 * m) * δ i₀ by ring, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (NeZero.ne _))]
  have hval : iota δ d i₀ (x i₀) = ((2 * (m * v) : ℕ) : ZMod (2 * d)) := by
    rw [hcast, iota_natCast δ d i₀ hdvd2, hq]; push_cast; ring
  have h2d : ω ^ (2 * d) = 1 := by rw [pow_mul, hω, hζ]
  rw [hpair, hval, omegaPow_natCast d S ω h2d, pow_mul, hω]
  have hm0 : m ≠ 0 := by rintro rfl; exact NeZero.ne d (by rw [hm, mul_zero])
  have hmv1 : 0 < m * v := Nat.mul_pos (Nat.pos_of_ne_zero hm0) hvpos
  have hmv2 : m * v < d := by
    calc m * v < m * δ i₀ := Nat.mul_lt_mul_of_pos_left hvlt (Nat.pos_of_ne_zero hm0)
      _ = d := by rw [hm, mul_comm]
  exact hζu _ hmv1 hmv2

theorem eq_zero_or_eq_of_omegaPow_mul_eq (ζ : S) (hζ : ζ ^ d = 1) (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j))
    (hω : ω ^ 2 = ζ) (ε : S) (hε : ε ≠ 0) (b : ZMod (2 * d)) (hb : omegaPow d S ω b * ε = ε) :
    b = 0 ∨ b = (d : ZMod (2 * d)) := by
  have h2 : NeZero (2 * d) := ⟨mul_ne_zero two_ne_zero (NeZero.ne d)⟩

  have hsq : ζ ^ b.val * ε = ε := by
    have e1 : ζ ^ b.val = omegaPow d S ω b * omegaPow d S ω b := by
      rw [← hω, ← pow_mul, omegaPow, ← pow_add]; congr 1; ring
    rw [e1, mul_assoc, hb, hb]

  set r := b.val % d with hr
  have hζr : ζ ^ b.val = ζ ^ r := by
    conv_lhs => rw [← Nat.mod_add_div b.val d, pow_add, pow_mul, hζ, one_pow, mul_one]
  rw [hζr] at hsq
  have hr0 : r = 0 := by
    by_contra hr0
    have hu := hζu r (Nat.pos_of_ne_zero hr0) (hr ▸ Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne d)))
    have : (1 - ζ ^ r) * ε = 0 := by rw [sub_mul, one_mul, hsq, sub_self]
    exact hε ((hu.mul_right_eq_zero).mp this)

  have hdvd : d ∣ b.val := Nat.dvd_of_mod_eq_zero (hr ▸ hr0 : b.val % d = 0)
  obtain ⟨q, hq⟩ := hdvd
  have hlt : b.val < 2 * d := ZMod.val_lt b
  have hq2 : q < 2 := by
    rw [hq, mul_comm] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hbv : b = ((b.val : ℕ) : ZMod (2 * d)) := (ZMod.natCast_zmod_val b).symm
  interval_cases q
  · left; rw [hbv, hq, mul_zero, Nat.cast_zero]
  · right; rw [hbv, hq, mul_one]

end Basic

end SchrodingerRepresentation.HeisenbergAutomorphismExistence

namespace SchrodingerRepresentation
namespace HeisenbergAutomorphismExistence

section Inj

variable {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] {S : Type} [CommRing S] (ω : S)
  {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ)

theorem isUnit_omegaPow (hω2d : ω ^ (2 * d) = 1) (a : ZMod (2 * d)) : IsUnit (omegaPow d S ω a) := by
  unfold omegaPow
  exact (IsUnit.of_pow_eq_one hω2d (mul_ne_zero two_ne_zero (NeZero.ne d))).pow _

theorem parts_eq_of_smul_schrodMat_eq (hδd : ∏ i, δ i = d) (ζ : S) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ) (ε : S) (hε : ε ≠ 0)
    (w₁ w₂ : Heis δ d) (h : ε • schrodMat δ d S ω e w₁ = ε • schrodMat δ d S ω e w₂) :
    w₁.h = w₂.h ∧ w₁.k = w₂.k ∧ omegaPow d S ω (w₁.a - w₂.a) * ε = ε := by
  have h2d : ω ^ (2 * d) = 1 := by rw [pow_mul, hω, hζ]
  have hu := isUnit_omegaPow d ω h2d
  have hent : ∀ i j, ε * schrodMat δ d S ω e w₁ i j = ε * schrodMat δ d S ω e w₂ i j := fun i j => by
    have := congrFun (congrFun h i) j
    simpa [Matrix.smul_apply] using this

  have hh : w₁.h = w₂.h := by
    by_contra hne
    have h1 := hent (e.symm (0 + w₁.h)) (e.symm 0)
    rw [schrodMat_entry, schrodMat_entry_ne δ d ω e w₂ 0 w₁.h hne, mul_zero] at h1
    exact hε ((hu _).mul_left_eq_zero.mp h1)
  refine ⟨hh, ?_, ?_⟩
  ·
    by_contra hk
    have hy : ∀ y, ε * omegaPow d S ω (w₁.a + pair δ d w₁.k y) = ε * omegaPow d S ω (w₂.a + pair δ d w₂.k y) := by
      intro y
      have h1 := hent (e.symm (y + w₁.h)) (e.symm y)
      rw [schrodMat_entry] at h1
      rw [hh] at h1
      rwa [schrodMat_entry] at h1
    have h0 := hy 0
    simp only [pair_zero_right, add_zero] at h0
    obtain ⟨y, hyu⟩ := exists_isUnit_one_sub_omegaPow_pair δ d ω hδd ζ hζ hζu hω (w₁.k - w₂.k) (sub_ne_zero.mpr hk)
    have key : omegaPow d S ω (pair δ d (w₁.k - w₂.k) y) * ε = ε := by
      have h1 := hy y
      rw [omegaPow_add d S ω h2d, omegaPow_add d S ω h2d] at h1

      have h2 : ε * omegaPow d S ω (pair δ d w₁.k y) * omegaPow d S ω w₂.a =
          ε * omegaPow d S ω (pair δ d w₂.k y) * omegaPow d S ω w₂.a := by
        linear_combination h1 - (omegaPow d S ω (pair δ d w₁.k y)) * h0
      have h3 := (hu w₂.a).mul_right_cancel h2

      have h4 : omegaPow d S ω (pair δ d (w₁.k - w₂.k) y) * omegaPow d S ω (pair δ d w₂.k y) =
          omegaPow d S ω (pair δ d w₁.k y) := by
        rw [← omegaPow_add d S ω h2d, ← pair_add_left, sub_add_cancel]
      have h5 : omegaPow d S ω (pair δ d (w₁.k - w₂.k) y) * ε * omegaPow d S ω (pair δ d w₂.k y) =
          ε * omegaPow d S ω (pair δ d w₂.k y) := by
        linear_combination ε * h4 + h3
      exact (hu _).mul_right_cancel h5
    rw [pair_comm] at key
    have : (1 - omegaPow d S ω (pair δ d y (w₁.k - w₂.k))) * ε = 0 := by rw [sub_mul, one_mul, key, sub_self]
    exact hε (hyu.mul_right_eq_zero.mp this)
  ·
    have h0 := hent (e.symm (0 + w₁.h)) (e.symm 0)
    rw [schrodMat_entry, hh, schrodMat_entry] at h0
    simp only [pair_zero_right, add_zero] at h0
    have h4 : omegaPow d S ω (w₁.a - w₂.a) * omegaPow d S ω w₂.a = omegaPow d S ω w₁.a := by
      rw [← omegaPow_add d S ω h2d, sub_add_cancel]
    have h5 : omegaPow d S ω (w₁.a - w₂.a) * ε * omegaPow d S ω w₂.a = ε * omegaPow d S ω w₂.a := by
      linear_combination ε * h4 + h0
    exact (hu _).mul_right_cancel h5

end Inj

end SchrodingerRepresentation.HeisenbergAutomorphismExistence

namespace SchrodingerRepresentation
namespace HeisenbergAutomorphismExistence

section Parity

variable {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] {S : Type} [CommRing S] (ω : S)
  {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ)

def par : ZMod (2 * d) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 d) (ZMod 2)

omit [NeZero d] in
theorem par_natCast (m : ℕ) : par d (m : ZMod (2 * d)) = (m : ZMod 2) := map_natCast (par d) m

theorem par_pair (hδd : ∏ i, δ i = d) (k h : LevelGroupAuxType δ) : par d (pair δ d k h) = 0 := by
  rw [pair, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hdvd : δ i ∣ d := hδd ▸ Finset.dvd_prod_of_mem δ (Finset.mem_univ i)
  rw [← ZMod.natCast_zmod_val (k i * h i), iota_natCast δ d i (Dvd.dvd.mul_left hdvd 2), map_mul, par_natCast,
    Nat.mul_div_assoc 2 hdvd, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]

theorem par_mul_a (hδd : ∏ i, δ i = d) (z z' : Heis δ d) : par d (z * z').a = par d z.a + par d z'.a := by
  rw [Heis.mul_a, map_add, map_add, par_pair δ d hδd, add_zero]

omit [NeZero d] in
theorem ZMod.two_add_one_eq_of_ne (x y : ZMod 2) (h : x ≠ y) : x + 1 = y := by
  fin_cases x <;> fin_cases y <;> simp_all <;> decide

theorem schrodMat_shift (hω2d : ω ^ (2 * d) = 1) (w : Heis δ d) (b : ZMod (2 * d)) :
    schrodMat δ d S ω e ⟨w.a + b, w.h, w.k⟩ = omegaPow d S ω b • schrodMat δ d S ω e w := by
  ext i j
  rw [schrodMat_apply, Matrix.smul_apply, schrodMat_apply, smul_eq_mul]
  split_ifs
  · rw [show w.a + b + pair δ d w.k (e j) = b + (w.a + pair δ d w.k (e j)) by abel, omegaPow_add d S ω hω2d]
  · rw [mul_zero]

theorem odd_of_omegaPow_d_mul_eq (ζ : S) (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ)
    (ε : S) (hε : ε ≠ 0) (hA : omegaPow d S ω (d : ZMod (2 * d)) * ε = ε) : ¬ 2 ∣ d := by
  rintro ⟨m, hm⟩
  have h2 : NeZero (2 * d) := ⟨mul_ne_zero two_ne_zero (NeZero.ne d)⟩
  have hval : omegaPow d S ω (d : ZMod (2 * d)) = ζ ^ m := by
    rw [omegaPow, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := Nat.pos_of_ne_zero (NeZero.ne d); omega), hm, pow_mul, hω]
  rw [hval] at hA
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact NeZero.ne d (by rw [hm, mul_zero]))
  have hmd : m < d := by omega
  have : (1 - ζ ^ m) * ε = 0 := by rw [sub_mul, one_mul, hA, sub_self]
  exact hε ((hζu m hm0 hmd).mul_right_eq_zero.mp this)

omit [NeZero d] in
theorem par_d_eq_one (hd : ¬ 2 ∣ d) : par d (d : ZMod (2 * d)) = 1 := by
  rw [par_natCast, ZMod.natCast_eq_one_iff_odd]
  exact Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hd)

end Parity

end SchrodingerRepresentation.HeisenbergAutomorphismExistence

namespace SchrodingerRepresentation
namespace HeisenbergAutomorphismExistence

section Main

variable {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] {S : Type} [CommRing S] (ω : S)
  {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ)

omit [∀ i, NeZero (δ i)] [NeZero d] in
theorem smul_mul_smul_of_idem {m : ℕ} (ε : S) (hε : IsIdempotentElem ε) (A B : Matrix (Fin m) (Fin m) S) :
    (ε • A) * (ε • B) = ε • (A * B) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hε.eq]

def conj (T Ti : Matrix (Fin n) (Fin n) S) (z : Heis δ d) : Matrix (Fin n) (Fin n) S :=
  T * schrodMat δ d S ω e z * Ti

theorem conj_mul (hω2d : ω ^ (2 * d) = 1) (T Ti : Matrix (Fin n) (Fin n) S) (hTiT : Ti * T = 1) (z z' : Heis δ d) :
    conj δ d ω e T Ti (z * z') = conj δ d ω e T Ti z * conj δ d ω e T Ti z' := by
  unfold conj
  rw [(schrodMat_one_and_schrodMat_mul δ d S ω hω2d e).2,
    Matrix.mul_assoc (T * schrodMat δ d S ω e z) Ti, ← Matrix.mul_assoc Ti, ← Matrix.mul_assoc Ti, hTiT,
    Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

theorem conj_cen (T Ti : Matrix (Fin n) (Fin n) S) (hTTi : T * Ti = 1) (a : ZMod (2 * d)) :
    conj δ d ω e T Ti (Heis.cen a) = schrodMat δ d S ω e (Heis.cen a) := by
  unfold conj
  rw [schrodMat_cen, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hTTi]

theorem schrodMat_eq_conj (T Ti : Matrix (Fin n) (Fin n) S) (hTiT : Ti * T = 1) (z : Heis δ d) :
    schrodMat δ d S ω e z = Ti * conj δ d ω e T Ti z * T := by
  unfold conj
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hTiT, Matrix.one_mul, Matrix.mul_assoc, hTiT, Matrix.mul_one]

theorem smul_conj_eq_smul_schrodMat (T Ti : Matrix (Fin n) (Fin n) S) (hTTi : T * Ti = 1) (ε : S) (w : Heis δ d → Heis δ d)
    (hw : ∀ z, ε • (T * schrodMat δ d S ω e z) = ε • (schrodMat δ d S ω e (w z) * T)) (z : Heis δ d) :
    ε • conj δ d ω e T Ti z = ε • schrodMat δ d S ω e (w z) := by
  unfold conj
  rw [← Matrix.smul_mul, hw z, Matrix.smul_mul, Matrix.mul_assoc, hTTi, Matrix.mul_one]

def wnorm (hA : Prop) [Decidable hA] (w : Heis δ d → Heis δ d) (z : Heis δ d) : Heis δ d :=
  if hA ∧ par d (w z).a ≠ par d z.a then ⟨(w z).a + (d : ZMod (2 * d)), (w z).h, (w z).k⟩ else w z

theorem wnorm_h (hA : Prop) [Decidable hA] (w : Heis δ d → Heis δ d) (z : Heis δ d) :
    (wnorm δ d hA w z).h = (w z).h := by
  unfold wnorm; split_ifs <;> rfl

theorem wnorm_k (hA : Prop) [Decidable hA] (w : Heis δ d → Heis δ d) (z : Heis δ d) :
    (wnorm δ d hA w z).k = (w z).k := by
  unfold wnorm; split_ifs <;> rfl

theorem par_wnorm (hA : Prop) [Decidable hA] (hAtrue : hA) (hd : ¬ 2 ∣ d) (w : Heis δ d → Heis δ d) (z : Heis δ d) :
    par d (wnorm δ d hA w z).a = par d z.a := by
  unfold wnorm
  split_ifs with h
  · change par d ((w z).a + (d : ZMod (2 * d))) = par d z.a
    rw [map_add, par_d_eq_one d hd]
    exact ZMod.two_add_one_eq_of_ne _ _ h.2
  · push Not at h
    exact h hAtrue

theorem smul_schrodMat_wnorm (hω2d : ω ^ (2 * d) = 1) (ε : S) (hAprop : Prop) [Decidable hAprop]
    (hAimp : hAprop → omegaPow d S ω (d : ZMod (2 * d)) * ε = ε) (w : Heis δ d → Heis δ d) (z : Heis δ d) :
    ε • schrodMat δ d S ω e (wnorm δ d hAprop w z) = ε • schrodMat δ d S ω e (w z) := by
  unfold wnorm
  split_ifs with h
  · rw [schrodMat_shift δ d ω e hω2d, smul_smul, mul_comm, hAimp h.1]
  · rfl

end Main

end SchrodingerRepresentation.HeisenbergAutomorphismExistence

namespace SchrodingerRepresentation
namespace HeisenbergAutomorphismExistence

section Final

variable {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] {S : Type} [CommRing S] (ω : S)
  {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ)

theorem exists_gam (hδd : ∏ i, δ i = d) (ζ : S) (hζ : ζ ^ d = 1) (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j))
    (hω : ω ^ 2 = ζ) (T : Matrix (Fin n) (Fin n) S) (hT : IsUnit T) (ε : S) (hε : IsIdempotentElem ε)
    (w : Heis δ d → Heis δ d)
    (hw : ∀ z, ε • (T * schrodMat δ d S ω e z) = ε • (schrodMat δ d S ω e (w z) * T)) :
    ∃ γ : Heis.Gam δ d, ∀ z, ε • (T * schrodMat δ d S ω e z) = ε • (schrodMat δ d S ω e (γ.1 z) * T) := by
  classical
  by_cases hε0 : ε = 0
  · exact ⟨1, fun z => by simp [hε0]⟩
  have h2d : ω ^ (2 * d) = 1 := by rw [pow_mul, hω, hζ]
  have hϑmul := (schrodMat_one_and_schrodMat_mul δ d S ω h2d e).2
  set Ti : Matrix (Fin n) (Fin n) S := ↑(hT.unit⁻¹) with hTi
  have hTTi : T * Ti = 1 := by rw [hTi]; exact hT.mul_val_inv
  have hTiT : Ti * T = 1 := by rw [hTi]; exact hT.val_inv_mul

  let hA : Prop := omegaPow d S ω (d : ZMod (2 * d)) * ε = ε
  set w' : Heis δ d → Heis δ d := wnorm δ d hA w with hw'

  have hC : ∀ z, ε • conj δ d ω e T Ti z = ε • schrodMat δ d S ω e (w' z) := fun z => by
    rw [hw', smul_schrodMat_wnorm δ d ω e h2d ε hA (fun h => h) w z, smul_conj_eq_smul_schrodMat δ d ω e T Ti hTTi ε w hw z]

  have hpar : hA → ∀ z, par d (w' z).a = par d z.a := fun hAtrue z => by
    rw [hw']
    exact par_wnorm δ d hA hAtrue (odd_of_omegaPow_d_mul_eq d ω ζ hζu hω ε hε0 hAtrue) w z

  have inj : ∀ w₁ w₂ : Heis δ d, ε • schrodMat δ d S ω e w₁ = ε • schrodMat δ d S ω e w₂ →
      (hA → par d w₁.a = par d w₂.a) → w₁ = w₂ := by
    intro w₁ w₂ h hp
    obtain ⟨hh, hk, ha⟩ := parts_eq_of_smul_schrodMat_eq δ d ω e hδd ζ hζ hζu hω ε hε0 w₁ w₂ h
    rcases eq_zero_or_eq_of_omegaPow_mul_eq d ω ζ hζ hζu hω ε hε0 _ ha with h0 | hd'
    · exact Heis.ext (sub_eq_zero.mp h0) hh hk
    · exfalso
      have hAtrue : hA := by show omegaPow d S ω (d : ZMod (2 * d)) * ε = ε; rw [← hd']; exact ha
      have hodd := odd_of_omegaPow_d_mul_eq d ω ζ hζu hω ε hε0 hAtrue
      have hp' := hp hAtrue
      have : par d (w₁.a - w₂.a) = 1 := by rw [hd', par_d_eq_one d hodd]
      rw [map_sub, hp', sub_self] at this
      exact zero_ne_one this

  have hmul : ∀ z z', w' (z * z') = w' z * w' z' := by
    intro z z'
    apply inj
    · rw [← hC, conj_mul δ d ω e h2d T Ti hTiT, ← smul_mul_smul_of_idem ε hε, hC, hC, smul_mul_smul_of_idem ε hε,
        hϑmul]
    · intro hAtrue
      rw [hpar hAtrue, par_mul_a δ d hδd, par_mul_a δ d hδd, hpar hAtrue, hpar hAtrue]

  have hinj : Function.Injective w' := by
    intro z₁ z₂ h12
    apply inj
    · rw [schrodMat_eq_conj δ d ω e T Ti hTiT z₁, schrodMat_eq_conj δ d ω e T Ti hTiT z₂, ← Matrix.smul_mul,
        ← Matrix.mul_smul, hC, ← Matrix.smul_mul, ← Matrix.mul_smul Ti, hC, h12]
    · intro hAtrue
      rw [← hpar hAtrue z₁, ← hpar hAtrue z₂, h12]
  have hbij : Function.Bijective w' := Finite.injective_iff_bijective.mp hinj

  let φ : Heis δ d →* Heis δ d := MonoidHom.mk' w' hmul
  let γ : MulAut (Heis δ d) := MulEquiv.ofBijective φ hbij
  have hγ : ∀ z, γ z = w' z := fun z => rfl
  have hγmem : γ ∈ Heis.Gam δ d := by
    intro a
    rw [hγ]
    apply inj
    · rw [← hC, conj_cen δ d ω e T Ti hTTi]
    · intro hAtrue
      rw [hpar hAtrue]
  refine ⟨⟨γ, hγmem⟩, fun z => ?_⟩
  change ε • (T * schrodMat δ d S ω e z) = ε • (schrodMat δ d S ω e (γ z) * T)
  rw [hγ]
  symm
  rw [← Matrix.smul_mul, ← hC, Matrix.smul_mul]
  unfold conj
  rw [Matrix.mul_assoc, hTiT, Matrix.mul_one]

end Final

end SchrodingerRepresentation.HeisenbergAutomorphismExistence

open SchrodingerRepresentation.HeisenbergAutomorphismExistence in
theorem solution
    {g : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (N : ℕ) (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    {S : Type} [CommRing S] (φB : B →+* S)
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) S) (hT : IsUnit T)
    (ε : S) (hε : IsIdempotentElem ε)
    (w : Heis δ (N + 1) → Heis δ (N + 1))
    (hw : ∀ z : Heis δ (N + 1), ε • (T * schrodMat δ (N + 1) S (φB ω) e z) =
      ε • (schrodMat δ (N + 1) S (φB ω) e (w z) * T)) :
    ∃ γ : (Heis.Gam (δ := δ) (d := N + 1)),
      ∀ z : Heis δ (N + 1), ε • (T * schrodMat δ (N + 1) S (φB ω) e z) =
        ε • (schrodMat δ (N + 1) S (φB ω) e (γ.1 z) * T) := by
  have hζS : φB ζ ^ (N + 1) = 1 := by rw [← map_pow, hζ, map_one]
  have hωS : φB ω ^ 2 = φB ζ := by rw [← map_pow, hω]
  have hζuS : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - φB ζ ^ j) := fun j hj hj' => by
    have := (hζu j hj hj').map φB
    rwa [map_sub, map_one, map_pow] at this
  exact exists_gam δ (N + 1) (φB ω) e hδd (φB ζ) hζS hζuS hωS T hT ε hε w hw

end
end S_AlgebraicGeometry_ThetaLevel_exists_gam_forall_smul_mul_schrodMat_eq_of_forall_smul_mul_schrodMat_eq
end FermatProofs
end
section

set_option autoImplicit false

open scoped BigOperators
open AlgebraicGeometry AlgebraicGeometry.ThetaLevel

theorem AlgebraicGeometry.ThetaLevel.exists_gam_forall_smul_mul_schrodMat_eq_of_forall_smul_mul_schrodMat_eq
    {g : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (N : ℕ) (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    {S : Type} [CommRing S] (φB : B →+* S)
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) S) (hT : IsUnit T)
    (ε : S) (hε : IsIdempotentElem ε)
    (w : Heis δ (N + 1) → Heis δ (N + 1))
    (hw : ∀ z : Heis δ (N + 1), ε • (T * schrodMat δ (N + 1) S (φB ω) e z) =
      ε • (schrodMat δ (N + 1) S (φB ω) e (w z) * T)) :
    ∃ γ : (Heis.Gam (δ := δ) (d := N + 1)),
      ∀ z : Heis δ (N + 1), ε • (T * schrodMat δ (N + 1) S (φB ω) e z) =
        ε • (schrodMat δ (N + 1) S (φB ω) e (γ.1 z) * T) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ThetaLevel_exists_gam_forall_smul_mul_schrodMat_eq_of_forall_smul_mul_schrodMat_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ThetaLevel_exists_units_smul_eq_smul_map_inter_of_forall_smul_mul_schrodMat_eq

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open AlgebraicGeometry AlgebraicGeometry.ThetaLevel

namespace SchrodingerRepresentation
namespace IntertwinerUnitScalar

variable {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] {S : Type} [CommRing S] (ω : S)
  {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ)

omit [∀ i, NeZero (δ i)] [NeZero d] in
theorem map_omegaPow {B : Type} [CommRing B] (φ : B →+* S) (ωB : B) (a : ZMod (2 * d)) :
    φ (omegaPow d B ωB a) = omegaPow d S (φ ωB) a := by
  simp [omegaPow, map_pow]

omit [∀ i, NeZero (δ i)] [NeZero d] in
theorem schrodMat_map {B : Type} [CommRing B] (φ : B →+* S) (ωB : B) (z : Heis δ d) :
    (schrodMat δ d B ωB e z).map φ = schrodMat δ d S (φ ωB) e z := by
  ext i j
  rw [Matrix.map_apply, schrodMat_apply, schrodMat_apply]
  split_ifs <;> simp [map_omegaPow]

theorem exists_unit (hδd : ∏ i, δ i = d) (ζ : S) (hζ : ζ ^ d = 1) (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j))
    (hω : ω ^ 2 = ζ) (T : Matrix (Fin n) (Fin n) S) (hT : IsUnit T) (ε : S) (hε : IsIdempotentElem ε)
    (γ : MulAut (Heis δ d)) (U : Matrix (Fin n) (Fin n) S) (hU : IsUnit U)
    (hUint : ∀ z, U * schrodMat δ d S ω e z = schrodMat δ d S ω e (γ z) * U)
    (hγ : ∀ z, ε • (T * schrodMat δ d S ω e z) = ε • (schrodMat δ d S ω e (γ z) * T)) :
    ∃ c : Sˣ, ε • T = ε • ((c : S) • U) := by
  classical

  set Ui : Matrix (Fin n) (Fin n) S := ↑(hU.unit⁻¹) with hUi
  have hUUi : U * Ui = 1 := by rw [hUi]; exact hU.mul_val_inv
  have hUiU : Ui * U = 1 := by rw [hUi]; exact hU.val_inv_mul
  set Ti : Matrix (Fin n) (Fin n) S := ↑(hT.unit⁻¹) with hTi
  have hTTi : T * Ti = 1 := by rw [hTi]; exact hT.mul_val_inv
  have hTiT : Ti * T = 1 := by rw [hTi]; exact hT.val_inv_mul

  have hUi_int : ∀ z, schrodMat δ d S ω e z * Ui = Ui * schrodMat δ d S ω e (γ z) := by
    intro z
    have h := congrArg (fun M => Ui * M * Ui) (hUint z)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUiU, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, hUUi,
      Matrix.mul_one] at h
    exact h

  have hD : ∀ z, (ε • (Ui * T)) * schrodMat δ d S ω e z = schrodMat δ d S ω e z * (ε • (Ui * T)) := by
    intro z
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_smul, hγ z, Matrix.mul_smul,
      ← Matrix.mul_assoc, ← hUi_int, Matrix.mul_assoc]
  have hD' : ∀ z, (ε • (Ti * U)) * schrodMat δ d S ω e z = schrodMat δ d S ω e z * (ε • (Ti * U)) := by
    intro z

    have h := hD z

    have h2 := congrArg (fun M => (Ti * U) * M * (Ti * U)) h
    simp only [Matrix.smul_mul, Matrix.mul_smul] at h2
    rw [show Ti * U * (Ui * T * schrodMat δ d S ω e z) * (Ti * U) = schrodMat δ d S ω e z * (Ti * U) by
        rw [← Matrix.mul_assoc (Ti * U), Matrix.mul_assoc Ti U, ← Matrix.mul_assoc U, hUUi, Matrix.one_mul, hTiT,
          Matrix.one_mul],
      show Ti * U * (schrodMat δ d S ω e z * (Ui * T)) * (Ti * U) = Ti * U * schrodMat δ d S ω e z by
        rw [Matrix.mul_assoc (Ti * U), Matrix.mul_assoc (schrodMat δ d S ω e z), Matrix.mul_assoc Ui,
          ← Matrix.mul_assoc T, hTTi, Matrix.one_mul, hUiU, Matrix.mul_one]] at h2
    rw [Matrix.smul_mul, Matrix.mul_smul]
    exact h2.symm

  obtain ⟨c₀, hc₀⟩ := exists_eq_smul_one_of_forall_mul_schrodMat_eq_schrodMat_mul δ d hδd S ζ ω hζ hζu hω e _ hD
  obtain ⟨c₁, hc₁⟩ := exists_eq_smul_one_of_forall_mul_schrodMat_eq_schrodMat_mul δ d hδd S ζ ω hζ hζu hω e _ hD'

  have hprod : (ε • (Ui * T)) * (ε • (Ti * U)) = ε • (1 : Matrix (Fin n) (Fin n) S) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hε.eq, Matrix.mul_assoc, ← Matrix.mul_assoc T, hTTi,
      Matrix.one_mul, hUiU]
  rw [hc₀, hc₁, smul_mul_smul_comm, Matrix.one_mul] at hprod
  have hεc₀ : ε • (ε • (Ui * T)) = ε • (Ui * T) := by rw [smul_smul, hε.eq]
  rw [hc₀, smul_smul] at hεc₀
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · exact ⟨1, Matrix.ext fun i _ => (IsEmpty.false i).elim⟩
  have e1 : c₀ * c₁ = ε := by
    have := congrFun (congrFun hprod i₀) i₀
    simpa using this
  have e2 : ε * c₀ = c₀ := by
    have := congrFun (congrFun hεc₀ i₀) i₀
    simpa using this

  refine ⟨⟨ε * c₀ + (1 - ε), ε * c₁ + (1 - ε), ?_, ?_⟩, ?_⟩
  · have : (ε * c₀ + (1 - ε)) * (ε * c₁ + (1 - ε)) = ε * ε * (c₀ * c₁) + (1 - ε) * (1 - ε) + ε * (1 - ε) * (c₀ + c₁) := by
      ring
    rw [this, e1, hε.eq, show (1 - ε) * (1 - ε) = 1 - ε by rw [mul_sub, mul_one, sub_mul, one_mul, hε.eq, sub_self, sub_zero],
      show ε * (1 - ε) = 0 by rw [mul_sub, mul_one, hε.eq, sub_self], zero_mul, add_zero, hε.eq, add_sub_cancel]
  · have : (ε * c₁ + (1 - ε)) * (ε * c₀ + (1 - ε)) = ε * ε * (c₀ * c₁) + (1 - ε) * (1 - ε) + ε * (1 - ε) * (c₀ + c₁) := by
      ring
    rw [this, e1, hε.eq, show (1 - ε) * (1 - ε) = 1 - ε by rw [mul_sub, mul_one, sub_mul, one_mul, hε.eq, sub_self, sub_zero],
      show ε * (1 - ε) = 0 by rw [mul_sub, mul_one, hε.eq, sub_self], zero_mul, add_zero, hε.eq, add_sub_cancel]
  ·
    change ε • T = ε • ((ε * c₀ + (1 - ε)) • U)
    have hT' : ε • T = U * (ε • (Ui * T)) := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, hUUi, Matrix.one_mul]
    rw [hT', hc₀, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    congr 1
    rw [mul_add, ← mul_assoc, hε.eq, e2, mul_sub, mul_one, hε.eq, sub_self, add_zero]

end SchrodingerRepresentation.IntertwinerUnitScalar

open SchrodingerRepresentation.IntertwinerUnitScalar in
theorem solution
    {g : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (N : ℕ) (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    (hint : ∀ γ : (Heis.Gam (δ := δ) (d := N + 1)), ∃ U : Matrix (Fin (N + 1)) (Fin (N + 1)) B, IsIntertwiner δ (N + 1) B ω e γ.1 U)
    {S : Type} [CommRing S] (φB : B →+* S)
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) S) (hT : IsUnit T)
    (ε : S) (hε : IsIdempotentElem ε)
    (γ : (Heis.Gam (δ := δ) (d := N + 1)))
    (hγ : ∀ z : Heis δ (N + 1), ε • (T * schrodMat δ (N + 1) S (φB ω) e z) =
      ε • (schrodMat δ (N + 1) S (φB ω) e (γ.1 z) * T)) :
    ∃ c : Sˣ, ε • T = ε • ((c : S) • (ThetaLevel.inter δ (N + 1) B ω e γ.1).map φB) := by
  obtain ⟨hUu, hUint⟩ := isIntertwiner_inter δ (N + 1) B ω e γ.1 (hint γ)
  have hζS : φB ζ ^ (N + 1) = 1 := by rw [← map_pow, hζ, map_one]
  have hωS : φB ω ^ 2 = φB ζ := by rw [← map_pow, hω]
  have hζuS : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - φB ζ ^ j) := fun j hj hj' => by
    have := (hζu j hj hj').map φB
    rwa [map_sub, map_one, map_pow] at this
  have hU : IsUnit ((inter δ (N + 1) B ω e γ.1).map φB) :=
    hUu.map (RingHom.mapMatrix φB : Matrix (Fin (N + 1)) (Fin (N + 1)) B →+* Matrix (Fin (N + 1)) (Fin (N + 1)) S)
  have hUintS : ∀ z, (inter δ (N + 1) B ω e γ.1).map φB * schrodMat δ (N + 1) S (φB ω) e z =
      schrodMat δ (N + 1) S (φB ω) e (γ.1 z) * (inter δ (N + 1) B ω e γ.1).map φB := by
    intro z
    have := congrArg (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) B => M.map φB) (hUint z)
    simpa only [Matrix.map_mul, schrodMat_map] using this
  exact exists_unit δ (N + 1) (φB ω) e hδd (φB ζ) hζS hζuS hωS T hT ε hε γ.1 _ hU hUintS hγ

end
end S_AlgebraicGeometry_ThetaLevel_exists_units_smul_eq_smul_map_inter_of_forall_smul_mul_schrodMat_eq
end FermatProofs
end
section

set_option autoImplicit false

open scoped BigOperators
p2m_open "AlgebraicGeometry AlgebraicGeometry.ThetaLevel~exists_eq_smul_one_of_forall_mul_schrodMat_eq_schrodMat_mul"

theorem AlgebraicGeometry.ThetaLevel.exists_units_smul_eq_smul_map_inter_of_forall_smul_mul_schrodMat_eq
    {g : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (N : ℕ) (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    (hint : ∀ γ : (Heis.Gam (δ := δ) (d := N + 1)), ∃ U : Matrix (Fin (N + 1)) (Fin (N + 1)) B, IsIntertwiner δ (N + 1) B ω e γ.1 U)
    {S : Type} [CommRing S] (φB : B →+* S)
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) S) (hT : IsUnit T)
    (ε : S) (hε : IsIdempotentElem ε)
    (γ : (Heis.Gam (δ := δ) (d := N + 1)))
    (hγ : ∀ z : Heis δ (N + 1), ε • (T * schrodMat δ (N + 1) S (φB ω) e z) =
      ε • (schrodMat δ (N + 1) S (φB ω) e (γ.1 z) * T)) :
    ∃ c : Sˣ, ε • T = ε • ((c : S) • (ThetaLevel.inter δ (N + 1) B ω e γ.1).map φB) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ThetaLevel_exists_units_smul_eq_smul_map_inter_of_forall_smul_mul_schrodMat_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ThetaLevel_exists_idempotents_gam_units_mul_eq_mul_inter_of_forall_mul_schrodMat_eq

set_option autoImplicit false

open scoped BigOperators
open AlgebraicGeometry AlgebraicGeometry.ThetaLevel

namespace IdempotentUnitSums

theorem mul_sum_mul_eq {S : Type} [CommRing S] {m : ℕ} {ε : Fin m → S} (hε : CompleteOrthogonalIdempotents ε)
    (a : Fin m → S) (p : Fin m) : ε p * ∑ q, ε q * a q = ε p * a p := by
  rw [Finset.mul_sum, Finset.sum_eq_single p (fun q _ hq => by rw [← mul_assoc, hε.ortho (Ne.symm hq), zero_mul])
    (fun h => absurd (Finset.mem_univ p) h), ← mul_assoc, (hε.idem p).eq]

theorem sum_mul_mul_sum_mul_eq_one {S : Type} [CommRing S] {m : ℕ} {ε : Fin m → S} (hε : CompleteOrthogonalIdempotents ε)
    (a b : Fin m → S) (hab : ∀ p, a p * b p = 1) : (∑ p, ε p * a p) * (∑ q, ε q * b q) = 1 := by
  rw [Finset.sum_mul]
  have : ∀ p, ε p * a p * ∑ q, ε q * b q = ε p := fun p => by
    rw [mul_assoc, mul_comm (a p), ← mul_assoc, mul_sum_mul_eq hε b p, mul_assoc, mul_comm (b p), hab, mul_one]
  simp_rw [this]
  exact hε.complete

end IdempotentUnitSums

open IdempotentUnitSums in
theorem solution
    {g : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (N : ℕ) (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    (hint : ∀ γ : (Heis.Gam (δ := δ) (d := N + 1)), ∃ U : Matrix (Fin (N + 1)) (Fin (N + 1)) B, IsIntertwiner δ (N + 1) B ω e γ.1 U)
    {S : Type} [CommRing S] (φB : B →+* S)
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) S) (hT : IsUnit T)
    (hmono : ∀ z : Heis δ (N + 1), ∃ (ε : ((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)) → S) (u : Sˣ),
      CompleteOrthogonalIdempotents ε ∧
        T * schrodMat δ (N + 1) S (φB ω) e z =
          (∑ c, ε c • ((u : S) • schrodMat δ (N + 1) S (φB ω) e ⟨0, c.1, c.2⟩)) * T) :
    ∃ (m : ℕ) (ε : Fin m → S) (γ : Fin m → (Heis.Gam (δ := δ) (d := N + 1))) (c : Sˣ),
      CompleteOrthogonalIdempotents ε ∧
      ∀ k, ε k • T = ε k • ((c : S) • (ThetaLevel.inter δ (N + 1) B ω e ((γ k)⁻¹).1).map φB) := by
  classical
  obtain ⟨m, ε, w, hε, hw⟩ := AlgebraicGeometry.ThetaLevel.exists_completeOrthogonalIdempotents_forall_smul_mul_schrodMat_eq_smul_schrodMat_mul δ N hδd e B hd ζ hζ hζu ω hω φB T hT hmono
  have hγ : ∀ p, ∃ γ : Heis.Gam δ (N + 1), ∀ z,
      ε p • (T * schrodMat δ (N + 1) S (φB ω) e z) = ε p • (schrodMat δ (N + 1) S (φB ω) e (γ.1 z) * T) :=
    fun p => AlgebraicGeometry.ThetaLevel.exists_gam_forall_smul_mul_schrodMat_eq_of_forall_smul_mul_schrodMat_eq δ N hδd e B hd ζ hζ hζu ω hω φB T hT (ε p) (hε.idem p) (w p) (hw p)
  choose γ' hγ' using hγ
  have hc : ∀ p, ∃ c : Sˣ, ε p • T = ε p • ((c : S) • (inter δ (N + 1) B ω e (γ' p).1).map φB) :=
    fun p => AlgebraicGeometry.ThetaLevel.exists_units_smul_eq_smul_map_inter_of_forall_smul_mul_schrodMat_eq δ N hδd e B hd ζ hζ hζu ω hω hint φB T hT (ε p) (hε.idem p) (γ' p) (hγ' p)
  choose cp hcp using hc

  let c : Sˣ := Units.mkOfMulEqOne (∑ p, ε p * (cp p : S)) (∑ q, ε q * ((cp q)⁻¹ : Sˣ))
    (sum_mul_mul_sum_mul_eq_one hε _ _ fun p => Units.mul_inv (cp p))
  have hcval : (c : S) = ∑ p, ε p * (cp p : S) := rfl
  refine ⟨m, ε, fun p => (γ' p)⁻¹, c, hε, fun k => ?_⟩
  dsimp only
  rw [inv_inv, hcp k, smul_smul, smul_smul, hcval, mul_sum_mul_eq hε]
end S_AlgebraicGeometry_ThetaLevel_exists_idempotents_gam_units_mul_eq_mul_inter_of_forall_mul_schrodMat_eq
end FermatProofs
end
section

set_option autoImplicit false

open scoped BigOperators
open AlgebraicGeometry AlgebraicGeometry.ThetaLevel

theorem AlgebraicGeometry.ThetaLevel.exists_idempotents_gam_units_mul_eq_mul_inter_of_forall_mul_schrodMat_eq
    {g : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (N : ℕ) (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    (hint : ∀ γ : (Heis.Gam (δ := δ) (d := N + 1)), ∃ U : Matrix (Fin (N + 1)) (Fin (N + 1)) B, IsIntertwiner δ (N + 1) B ω e γ.1 U)
    {S : Type} [CommRing S] (φB : B →+* S)
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) S) (hT : IsUnit T)
    (hmono : ∀ z : Heis δ (N + 1), ∃ (ε : ((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)) → S) (u : Sˣ),
      CompleteOrthogonalIdempotents ε ∧
        T * schrodMat δ (N + 1) S (φB ω) e z =
          (∑ c, ε c • ((u : S) • schrodMat δ (N + 1) S (φB ω) e ⟨0, c.1, c.2⟩)) * T) :
    ∃ (m : ℕ) (ε : Fin m → S) (γ : Fin m → (Heis.Gam (δ := δ) (d := N + 1))) (c : Sˣ),
      CompleteOrthogonalIdempotents ε ∧
      ∀ k, ε k • T = ε k • ((c : S) • (ThetaLevel.inter δ (N + 1) B ω e ((γ k)⁻¹).1).map φB) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ThetaLevel_exists_idempotents_gam_units_mul_eq_mul_inter_of_forall_mul_schrodMat_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_idempotents_gam_units_schrodingerFrame_sigma_eq
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj
attribute [-simp] AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

namespace FrameTransitionMatrix

section Dict

variable {S O V : Type*} [CommRing S] [CommRing O] [AddCommGroup V] [Module O V]
  (bs : S →+* O) {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → V)

def Φ (c : ι → S) : V := ∑ i, bs (c i) • σ i

omit [DecidableEq ι] in
theorem Φ_add (a b : ι → S) : Φ bs σ (a + b) = Φ bs σ a + Φ bs σ b := by
  simp only [Φ, Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem Φ_smul (r : S) (a : ι → S) : Φ bs σ (r • a) = bs r • Φ bs σ a := by
  simp only [Φ, Pi.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum, smul_smul]

theorem Φ_single (x : ι) (r : S) : Φ bs σ (fun y => if y = x then r else 0) = bs r • σ x := by
  simp only [Φ]
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (fun h => absurd (Finset.mem_univ x) h)]
  simp

omit [DecidableEq ι] in

theorem map_Φ (U : V → V) (hUa : ∀ v w, U (v + w) = U v + U w) (hUs : ∀ (r : S) (v : V), U (bs r • v) = bs r • U v)
    (T : Matrix ι ι S) (hT : ∀ x, U (σ x) = Φ bs σ (fun y => T y x)) (c : ι → S) :
    U (Φ bs σ c) = Φ bs σ (T.mulVec c) := by
  have hU0 : U 0 = 0 := by
    have h := hUa 0 0
    rw [add_zero] at h
    simpa using h
  let Uh : V →+ V := { toFun := U, map_zero' := hU0, map_add' := hUa }
  have hUsum : U (∑ i, bs (c i) • σ i) = ∑ i, U (bs (c i) • σ i) := map_sum Uh _ _
  simp only [Φ]
  rw [hUsum]
  simp_rw [hUs, hT, Φ, Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_smul, ← map_sum]
  congr 2
  simp only [Matrix.mulVec, dotProduct, mul_comm]

omit [Fintype ι] [DecidableEq ι] in

theorem map_linearCombination₂ (U : V → V) (hUa : ∀ v w, U (v + w) = U v + U w) (hUs : ∀ (r : S) (v : V), U (bs r • v) = bs r • U v)
    {κ : Type*} (s : Finset κ) (a : κ → S) (v : κ → V) :
    U (∑ i ∈ s, bs (a i) • v i) = ∑ i ∈ s, bs (a i) • U (v i) := by
  have hU0 : U 0 = 0 := by
    have h := hUa 0 0
    rw [add_zero] at h
    simpa using h
  let Uh : V →+ V := { toFun := U, map_zero' := hU0, map_add' := hUa }
  have : U (∑ i ∈ s, bs (a i) • v i) = ∑ i ∈ s, U (bs (a i) • v i) := map_sum Uh _ _
  rw [this]
  exact Finset.sum_congr rfl fun i _ => hUs _ _

variable (hσ : Function.Bijective (Φ bs σ))

noncomputable def mat (U : V → V) : Matrix ι ι S := fun y x => (hσ.2 (U (σ x))).choose y

omit [DecidableEq ι] in
theorem Φ_mat (U : V → V) (x : ι) : Φ bs σ (fun y => mat bs σ hσ U y x) = U (σ x) :=
  (hσ.2 (U (σ x))).choose_spec

omit [DecidableEq ι] in
theorem sum_mat_smul (U : V → V) (x : ι) : ∑ y, bs (mat bs σ hσ U y x) • σ y = U (σ x) := Φ_mat bs σ hσ U x

omit [DecidableEq ι] in
theorem mat_comp (U U' : V → V) (hUa : ∀ v w, U (v + w) = U v + U w) (hUs : ∀ (r : S) (v : V), U (bs r • v) = bs r • U v) :
    mat bs σ hσ (U ∘ U') = mat bs σ hσ U * mat bs σ hσ U' := by
  funext y x
  have h1 : Φ bs σ (fun y => mat bs σ hσ (U ∘ U') y x) = U (U' (σ x)) := Φ_mat bs σ hσ (U ∘ U') x
  have h2 : U (U' (σ x)) = Φ bs σ ((mat bs σ hσ U).mulVec fun z => mat bs σ hσ U' z x) := by
    rw [← Φ_mat bs σ hσ U' x]
    exact map_Φ bs σ U hUa hUs (mat bs σ hσ U) (fun z => (Φ_mat bs σ hσ U z).symm) _
  have := congrFun (hσ.1 (h1.trans h2)) y
  rw [this]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem mat_id : mat bs σ hσ id = 1 := by
  funext y x
  have h1 : Φ bs σ (fun y => mat bs σ hσ id y x) = σ x := Φ_mat bs σ hσ id x
  have h2 : Φ bs σ (fun y => (1 : Matrix ι ι S) y x) = σ x := by
    simp only [Matrix.one_apply]
    rw [Φ_single, map_one, one_smul]
  exact congrFun (hσ.1 (h1.trans h2.symm)) y

omit [DecidableEq ι] in

theorem mat_eq_of_cols (U : V → V) (M : Matrix ι ι S) (h : ∀ x, Φ bs σ (fun y => M y x) = U (σ x)) :
    mat bs σ hσ U = M := by
  funext y x
  exact congrFun (hσ.1 ((Φ_mat bs σ hσ U x).trans (h x).symm)) y

omit [DecidableEq ι] in

theorem mat_smul (U : V → V) (c : S) : mat bs σ hσ (fun v => bs c • U v) = c • mat bs σ hσ U := by
  funext y x
  have h1 := Φ_mat bs σ hσ (fun v => bs c • U v) x
  have h2 : Φ bs σ (fun y => (c • mat bs σ hσ U) y x) = bs c • U (σ x) := by
    rw [← Φ_mat bs σ hσ U x, ← Φ_smul]
    rfl
  exact congrFun (hσ.1 (h1.trans h2.symm)) y

omit hσ [DecidableEq ι] in

theorem Φ_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (c : κ → S) :
    Φ bs (σ ∘ e) c = Φ bs σ (fun x => c (e.symm x)) := by
  simp only [Φ, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ (fun i => by simp)

omit hσ [DecidableEq ι] in
theorem bijective_Φ_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (hσ : Function.Bijective (Φ bs σ)) :
    Function.Bijective (Φ bs (σ ∘ e)) := by
  have : Φ bs (σ ∘ e) = Φ bs σ ∘ (fun c : κ → S => fun x => c (e.symm x)) := funext fun c => Φ_comp_equiv bs σ e c
  rw [this]
  exact hσ.comp (Equiv.piCongrLeft' (fun _ => S) e).bijective

omit hσ [DecidableEq ι] in

theorem Φ_mulVec (M : Matrix ι ι S) (c : ι → S) : Φ bs σ (M.mulVec c) = ∑ j, bs (c j) • Φ bs σ (fun i => M i j) := by
  simp only [Φ, Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul, ← map_sum]
  congr 2
  simp only [Matrix.mulVec, dotProduct, mul_comm]

private noncomputable def _root_.FrameTransitionMatrix.trans (σ' : ι → V) : Matrix ι ι S := fun i j => (hσ.2 (σ' j)).choose i

p2m_export "FrameTransitionMatrix" "trans"
omit [DecidableEq ι] in
theorem Φ_trans_col (σ' : ι → V) (j : ι) : Φ bs σ (fun i => trans bs σ hσ σ' i j) = σ' j :=
  (hσ.2 (σ' j)).choose_spec

omit [DecidableEq ι] in
theorem sum_trans_smul (σ' : ι → V) (j : ι) : ∑ i, bs (trans bs σ hσ σ' i j) • σ i = σ' j := Φ_trans_col bs σ hσ σ' j

omit [DecidableEq ι] in
theorem Φ_trans_mulVec (σ' : ι → V) (c : ι → S) : Φ bs σ ((trans bs σ hσ σ').mulVec c) = Φ bs σ' c := by
  rw [Φ_mulVec]
  simp_rw [Φ_trans_col]
  rfl

theorem trans_mul_trans (σ' : ι → V) (hσ' : Function.Bijective (Φ bs σ')) :
    trans bs σ hσ σ' * trans bs σ' hσ' σ = 1 := by
  funext i x
  have h1 : Φ bs σ (fun i => (trans bs σ hσ σ' * trans bs σ' hσ' σ) i x) = σ x := by
    have : (fun i => (trans bs σ hσ σ' * trans bs σ' hσ' σ) i x) =
        (trans bs σ hσ σ').mulVec (fun l => trans bs σ' hσ' σ l x) := by
      funext i; simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [this, Φ_trans_mulVec, Φ_trans_col]
  have h2 : Φ bs σ (fun i => (1 : Matrix ι ι S) i x) = σ x := by
    simp only [Matrix.one_apply]
    rw [Φ_single, map_one, one_smul]
  exact congrFun (hσ.1 (h1.trans h2.symm)) i

end Dict

end FrameTransitionMatrix

open FrameTransitionMatrix _root_.AlgebraicGeometry.ThetaLevel in
theorem solution
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    (hint : ∀ γ : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)), ∃ U : Matrix (Fin (N + 1)) (Fin (N + 1)) B, ThetaLevel.IsIntertwiner δ (N + 1) B ω e γ.1 U)
    {S : Type} [CommRing S] (φB : B →+* S) (X : FramedPolarisedAbelianScheme g N n S)
    (F F' : Polarisation.SchrodingerFrame X.f X.L X.pol (𝟙 (Spec (CommRingCat.of S))) δ) :
    ∃ (m : ℕ) (ε : Fin m → S) (γ : Fin m → (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1))) (c : Sˣ),
      (∀ k, IsIdempotentElem (ε k)) ∧ (∑ k, ε k = 1) ∧ (∀ k l, k ≠ l → ε k * ε l = 0) ∧
      ∀ i : Fin (N + 1), F'.σ (e i) =
        ∑ j : Fin (N + 1),
          Polarisation.baseScalar X.f (𝟙 (Spec (CommRingCat.of S)))
            (∑ k, ε k * (c : S) * φB ((Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ k)⁻¹).1)) i j)) •
          F.σ (e j) := by
  classical

  have hdS : IsUnit ((N + 1 : ℕ) : S) := by simpa using hd.map φB
  have hζS : (φB ζ) ^ (N + 1) = 1 := by rw [← map_pow, hζ, map_one]
  have hζuS : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - (φB ζ) ^ j) := fun j hj hj' => by
    simpa using (hζu j hj hj').map φB
  have hωS : (φB ω) ^ 2 = φB ζ := by rw [← map_pow, hω]
  have hω2 : (φB ω) ^ (2 * (N + 1)) = 1 := by rw [pow_mul, hωS, hζS]
  let bs : S →+* Γ(pullback X.f (𝟙 (Spec (CommRingCat.of S))), ⊤) := baseScalarHom X.f (𝟙 (Spec (CommRingCat.of S)))
  have hbs : ∀ r : S, bs r = baseScalar X.f (𝟙 (Spec (CommRingCat.of S))) r := fun _ => rfl
  have lin : ∀ θ' : ThetaPt X.f X.L X.pol (𝟙 (Spec (CommRingCat.of S))),
      (∀ v w, θ'.act (v + w) = θ'.act v + θ'.act w) ∧ (∀ (r : S) v, θ'.act (bs r • v) = bs r • θ'.act v) :=
    fun θ' => ThetaPt.act_add_and_act_baseScalar_smul X.f X.L X.pol (𝟙 (Spec (CommRingCat.of S))) θ'
  have hσ : Function.Bijective (Φ bs (F.σ ∘ e)) := bijective_Φ_comp_equiv bs F.σ e F.basis
  have hσ' : Function.Bijective (Φ bs (F'.σ ∘ e)) := bijective_Φ_comp_equiv bs F'.σ e F'.basis

  set P : Matrix (Fin (N + 1)) (Fin (N + 1)) S := trans bs (F.σ ∘ e) hσ (F'.σ ∘ e) with hPdef
  have hP : ∀ j, F'.σ (e j) = ∑ i, bs (P i j) • F.σ (e i) := fun j =>
    (sum_trans_smul bs (F.σ ∘ e) hσ (F'.σ ∘ e) j).symm
  have hPunit : IsUnit P :=
    ⟨⟨P, trans bs (F'.σ ∘ e) hσ' (F.σ ∘ e),
      by rw [hPdef]; exact trans_mul_trans bs (F.σ ∘ e) hσ (F'.σ ∘ e) hσ',
      by rw [hPdef]; exact trans_mul_trans bs (F'.σ ∘ e) hσ' (F.σ ∘ e) hσ⟩, rfl⟩

  let χ : LevelGroupAuxType δ → AddChar (LevelGroupAuxType δ) S := fun k =>
    { toFun := thetaChar δ (N + 1) S (φB ω) k
      map_zero_eq_one' := by simp only [thetaChar, pair_zero_right, omegaPow_zero]
      map_add_eq_mul' := fun a b => by simp only [thetaChar, pair_add_right, omegaPow_add (N + 1) S (φB ω) hω2] }
  have hχ : ∀ k y, χ k y = thetaChar δ (N + 1) S (φB ω) k y := fun _ _ => rfl
  have hωu : IsUnit (φB ω) := IsUnit.of_pow_eq_one hω2 (by omega)
  let cz : Heis δ (N + 1) → Sˣ := fun z => (hωu.pow z.a.val).unit
  have hcz : ∀ z, ((cz z : Sˣ) : S) = omegaPow (N + 1) S (φB ω) z.a := fun z => by
    show (((hωu.pow z.a.val).unit : Sˣ) : S) = _
    rw [IsUnit.unit_spec]; rfl
  let ρ : Heis δ (N + 1) → ThetaPt X.f X.L X.pol (𝟙 (Spec (CommRingCat.of S))) := fun z =>
    ThetaPt.ofScalar (cz z) * F'.lift z.h * F'.dualLift (χ z.k)

  have hρ' : ∀ z j, (ρ z).act (F'.σ (e j)) =
      Φ bs (F'.σ ∘ e) (fun i => schrodMat δ (N + 1) S (φB ω) e z i j) := by
    intro z j
    show (ThetaPt.ofScalar (cz z) * F'.lift z.h * F'.dualLift (χ z.k)).act (F'.σ (e j)) = _
    rw [SchrodingerFrame.act_ofScalar_mul_lift_mul_dualLift_sigma X.f X.L X.pol (𝟙 (Spec (CommRingCat.of S))) δ (N + 1)
      (φB ω) hω2 F' z (χ z.k) (hχ z.k) (cz z) (hcz z) (e j)]
    simp only [Φ, schrodMat_apply, Function.comp_apply]
    rw [Finset.sum_eq_single (e.symm (e j + z.h)) (fun i _ hi => by
      rw [if_neg (fun h => hi (by rw [← h, Equiv.symm_apply_apply])), map_zero, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [if_pos (by rw [Equiv.apply_symm_apply]), Equiv.apply_symm_apply]
    rfl

  have hmono : ∀ z : Heis δ (N + 1), ∃ (ε : LevelGroupAuxType δ × LevelGroupAuxType δ → S) (u : Sˣ), CompleteOrthogonalIdempotents ε ∧
      P * schrodMat δ (N + 1) S (φB ω) e z =
        (∑ c, ε c • ((u : S) • schrodMat δ (N + 1) S (φB ω) e ⟨0, c.1, c.2⟩)) * P := by
    intro z
    obtain ⟨ε, u, hε, h9⟩ :=
      AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_completeOrthogonalIdempotents_forall_act_schrodingerFrame_eq
        g N n δ hδd S hdS (φB ζ) hζS hζuS (φB ω) hωS X F (ρ z)
    refine ⟨ε, u, hε, ?_⟩
    set W : Matrix (Fin (N + 1)) (Fin (N + 1)) S := mat bs (F.σ ∘ e) hσ (ρ z).act with hWdef
    have hWcol : ∀ j, (ρ z).act ((F.σ ∘ e) j) = Φ bs (F.σ ∘ e) (fun i => W i j) := fun j =>
      (Φ_mat bs (F.σ ∘ e) hσ (ρ z).act j).symm
    have hW : ∀ c, ε c • W = (ε c * (u : S)) • schrodMat δ (N + 1) S (φB ω) e ⟨0, c.1, c.2⟩ := by
      intro c
      ext i j
      have h1 : Φ bs (F.σ ∘ e) (fun i => (ε c • W) i j) = bs (ε c) • (ρ z).act (F.σ (e j)) := by
        have : (fun i => (ε c • W) i j) = ε c • (fun i => W i j) := rfl
        rw [this, Φ_smul, ← hWcol]
        rfl
      have h2 : Φ bs (F.σ ∘ e) (fun i => ((ε c * (u : S)) • schrodMat δ (N + 1) S (φB ω) e ⟨0, c.1, c.2⟩) i j) =
          bs (ε c) • (ρ z).act (F.σ (e j)) := by
        rw [hbs, h9 c (e j), ← hbs]
        simp only [Φ, Matrix.smul_apply, smul_eq_mul, schrodMat_apply, Function.comp_apply, zero_add]
        rw [Finset.sum_eq_single (e.symm (e j + c.1)) (fun i _ hi => by
          rw [if_neg (fun h => hi (by rw [← h, Equiv.symm_apply_apply])), mul_zero, map_zero, zero_smul])
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [if_pos (by rw [Equiv.apply_symm_apply]), Equiv.apply_symm_apply]
        rfl
      exact congrFun (hσ.1 (h1.trans h2.symm)) i
    have hDerivationWord_sum : W = ∑ c, ε c • ((u : S) • schrodMat δ (N + 1) S (φB ω) e ⟨0, c.1, c.2⟩) := by
      calc W = (∑ c, ε c) • W := by rw [hε.complete, one_smul]
        _ = ∑ c, ε c • W := Finset.sum_smul
        _ = _ := Finset.sum_congr rfl fun c _ => by rw [hW c, mul_smul]
    rw [← hDerivationWord_sum]
    ext i j
    have e1 : Φ bs (F.σ ∘ e) (fun i => (P * schrodMat δ (N + 1) S (φB ω) e z) i j) = (ρ z).act (F'.σ (e j)) := by
      have : (fun i => (P * schrodMat δ (N + 1) S (φB ω) e z) i j) =
          P.mulVec (fun l => schrodMat δ (N + 1) S (φB ω) e z l j) := by
        funext i; simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [this, hPdef, Φ_trans_mulVec, ← hρ']
    have e2 : Φ bs (F.σ ∘ e) (fun i => (W * P) i j) = (ρ z).act (F'.σ (e j)) := by
      have : (fun i => (W * P) i j) = W.mulVec (fun l => P l j) := by
        funext i; simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [this, ← map_Φ bs (F.σ ∘ e) (ρ z).act (lin _).1 (lin _).2 W hWcol, hPdef, Φ_trans_col]
      rfl
    exact congrFun (hσ.1 (e1.trans e2.symm)) i

  obtain ⟨m, ε, γ, c, hε, hk⟩ :=
    AlgebraicGeometry.ThetaLevel.exists_idempotents_gam_units_mul_eq_mul_inter_of_forall_mul_schrodMat_eq
      δ N hδd e B hd ζ hζ hζu ω hω hint φB P hPunit hmono
  refine ⟨m, ε, γ, c, hε.idem, hε.complete, fun k l hkl => hε.ortho hkl, fun i => ?_⟩
  have hPsum : P = ∑ k, ε k • ((c : S) • (ThetaLevel.inter δ (N + 1) B ω e ((γ k)⁻¹).1).map φB) := by
    calc P = (∑ k, ε k) • P := by rw [hε.complete, one_smul]
      _ = ∑ k, ε k • P := Finset.sum_smul
      _ = _ := Finset.sum_congr rfl fun k _ => hk k
  rw [hP i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hbs]
  congr 2
  rw [hPsum]
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.transpose_apply, mul_assoc]
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_idempotents_gam_units_schrodingerFrame_sigma_eq
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Polarisation.ThetaPt.instMul AlgebraicGeometry.Polarisation.ThetaPt.instPowInt AlgebraicGeometry.Polarisation.ThetaPt.instDiv AlgebraicGeometry.Polarisation.ThetaPt.instGroup AlgebraicGeometry.Polarisation.ThetaPt.instInv AlgebraicGeometry.Polarisation.ThetaPt.instOne AlgebraicGeometry.Polarisation.PtGrp.instGroup AlgebraicGeometry.Polarisation.ThetaPt.instPowNat CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_homMk GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instAddCommGroup GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instDistribMulAction GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instInhabited GoodReductionJacobian.RelativeGroupLaw.isIso_endKerStr_schemeHomOverId TateModule.instModule TateModule.instSMul GaloisRepAdic.instAddCommGroup GaloisRepAdic.instFree GaloisRepAdic.instFinite GaloisRepAdic.instModule ResidualGaloisRep.instModule ResidualGaloisRep.instModuleFinite ResidualGaloisRep.instAddCommGroup WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instFinite TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup
attribute [-instance] TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.Polarisation.ThetaPt.mul_pt AlgebraicGeometry.Polarisation.ThetaPt.ofScalar_pt AlgebraicGeometry.Polarisation.baseScalarHom_apply AlgebraicGeometry.Polarisation.ThetaPt.ofUnit_pt AlgebraicGeometry.Polarisation.translateIso_hom AlgebraicGeometry.Polarisation.ThetaPt.inv_pt AlgebraicGeometry.Polarisation.translateIso_inv AlgebraicGeometry.Polarisation.ThetaPt.one_pt AlgebraicGeometry.Scheme.Modules.fibration.autOfIso_hom_fiber AlgebraicGeometry.Scheme.Modules.fibration.autOfIso_hom_base AlgebraicGeometry.Scheme.Modules.homothety_app AlgebraicGeometry.Polarisation.ThetaPt.ptHom_apply AlgebraicGeometry.Scheme.Modules.fibration_map_toFunctor CategoryTheory.Pseudofunctor.CoGrothendieck.homMk_base CategoryTheory.Pseudofunctor.CoGrothendieck.isoMk_hom AlgebraicGeometry.RiemannForm.thetaGroup.pt_liftOfIso AlgebraicGeometry.RiemannForm.modulePair_fiber AlgebraicGeometry.RiemannForm.pt_levelLift AlgebraicGeometry.RiemannForm.modulePair_base AlgebraicGeometry.RiemannForm.thetaGroup.pt_apply AlgebraicGeometry.RiemannForm.translationIso_hom AlgebraicGeometry.Scheme.Modules.fibration_obj CategoryTheory.Pseudofunctor.CoGrothendieck.homMk_fiber AlgebraicGeometry.RiemannForm.ofUnitPt_toUnitPt AlgebraicGeometry.RiemannForm.toUnitPt_coe AlgebraicGeometry.RiemannForm.toUnitPt_ofUnitPt AlgebraicGeometry.RiemannForm.ofUnitPt_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.ofPoint_toPoint GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_map_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.torsionByEquiv_symm_apply_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_ofPoint GoodReductionJacobian.RelativeGroupLaw.AlgPoints.torsionByEquiv_apply_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.equivPoint_symm_apply GoodReductionJacobian.RelativeGroupLaw.AlgPoints.mapPoint_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_smul_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.equivPoint_apply NeronModelInfra.schemeHomOverNpow_succ NeronModelInfra.schemeHomOverNpow_zero NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left
attribute [-simp] NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe TateModule.smul_apply TateModule.coe_mulP TateModule.proj_apply TateModule.coe_add TateModule.coe_sub WeierstrassCurve.tateModuleRepOfBasis_V TateModule.coe_zero TateModule.rep_apply WeierstrassCurve.tateModuleRep_V WeierstrassCurve.tateModuleRepOfBasis_ρ_apply GaloisRep.padicIntToRingLevel_apply TateModule.coe_neg WeierstrassCurve.tateModuleRep_ρ_apply GaloisRepAdic.mk.injEq GaloisRepAdic.mk.sizeOf_spec GaloisRepAdic.Equiv.mk.sizeOf_spec GaloisRepAdic.Equiv.mk.injEq ResidualGaloisRep.mk.sizeOf_spec ResidualGaloisRep.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq ResidualGaloisRep.Equiv.mk.sizeOf_spec ResidualGaloisRep.Equiv.mk.injEq AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc
attribute [-simp] AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans
attribute [-simp] IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_idempotents_gam_units_schrodingerFrame_sigma_eq
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    (hint : ∀ γ : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)), ∃ U : Matrix (Fin (N + 1)) (Fin (N + 1)) B, ThetaLevel.IsIntertwiner δ (N + 1) B ω e γ.1 U)
    {S : Type} [CommRing S] (φB : B →+* S) (X : FramedPolarisedAbelianScheme g N n S)
    (F F' : Polarisation.SchrodingerFrame X.f X.L X.pol (𝟙 (Spec (CommRingCat.of S))) δ) :
    ∃ (m : ℕ) (ε : Fin m → S) (γ : Fin m → (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1))) (c : Sˣ),
      (∀ k, IsIdempotentElem (ε k)) ∧ (∑ k, ε k = 1) ∧ (∀ k l, k ≠ l → ε k * ε l = 0) ∧
      ∀ i : Fin (N + 1), F'.σ (e i) =
        ∑ j : Fin (N + 1),
          Polarisation.baseScalar X.f (𝟙 (Spec (CommRingCat.of S)))
            (∑ k, ε k * (c : S) * φB ((Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ k)⁻¹).1)) i j)) •
          F.σ (e j) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_idempotents_gam_units_schrodingerFrame_sigma_eq.solution
end
