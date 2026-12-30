import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin

noncomputable section
open Matrix UpperHalfPlane MatrixGroups PeriodPair

namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem sl2_lower_row_ne_zero (g : SL(2, ℤ)) (τ : ℍ) : ((g 1 0 : ℂ) * τ + g 1 1) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp at him hre
  have hτ : 0 < τ.im := τ.im_pos
  have hc' : g 1 0 = 0 := by
    rcases him with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hτ.ne'
  have hd : g 1 1 = 0 := by
    simp [hc'] at hre
    exact_mod_cast hre
  have hdet := g.2
  rw [Matrix.det_fin_two] at hdet
  change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at hdet
  rw [hc', hd] at hdet
  simp at hdet

private theorem one_div_div_sq (m x : ℂ) : 1 / (x / m) ^ 2 = m ^ 2 * (1 / x ^ 2) := by
  rw [div_pow, one_div_div, mul_one_div]

private def SpecialLinearIndexEquiv (g : SL(2, ℤ)) : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun l := l ᵥ* g.1
  invFun l := l ᵥ* (g⁻¹).1
  left_inv l := by
    simp only [Matrix.vecMul_vecMul]
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.vecMul_one]
  right_inv l := by
    simp only [Matrix.vecMul_vecMul]
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.vecMul_one]

private theorem smul_mul_add_eq_specialLinearIndexEquiv_div_for_lattice (g : SL(2, ℤ)) (τ : ℍ) (l : Fin 2 → ℤ) :
    ((g • τ : ℍ) : ℂ) * (l 0 : ℂ) + (l 1 : ℂ) =
      ((τ : ℂ) * ((SpecialLinearIndexEquiv g l) 0 : ℂ) + ((SpecialLinearIndexEquiv g l) 1 : ℂ)) / ((g 1 0 : ℂ) * τ + g 1 1) := by
  have hm := sl2_lower_row_ne_zero g τ
  rw [coe_specialLinearGroup_apply]
  simp only [SpecialLinearIndexEquiv, Equiv.coe_fn_mk, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    algebraMap_int_eq, eq_intCast, Int.cast_add, Int.cast_mul]
  push_cast
  have hinv : ((g 1 0 : ℂ) * τ + g 1 1) * ((g 1 0 : ℂ) * τ + g 1 1)⁻¹ = 1 := mul_inv_cancel₀ hm
  rw [div_eq_mul_inv, div_eq_mul_inv]
  linear_combination (-(l 1 : ℂ)) * hinv

private theorem periodCoord_smul_sub_one (g : SL(2, ℤ)) (τ : ℍ) (v : V) :
    zz ((g • τ : ℍ) : ℂ) v - 1 = (zz τ (rm (v - ![0, 1]) g + ![0, 1]) - 1) / ((g 1 0 : ℂ) * τ + g 1 1) := by
  have hm := sl2_lower_row_ne_zero g τ
  rw [coe_specialLinearGroup_apply]
  simp only [zz, rm, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply,
    Matrix.map_apply, algebraMap_int_eq, eq_intCast]
  simp
  have hinv : ((g 1 0 : ℂ) * τ + g 1 1) * ((g 1 0 : ℂ) * τ + g 1 1)⁻¹ = 1 := mul_inv_cancel₀ hm
  rw [div_eq_mul_inv, div_eq_mul_inv]
  linear_combination (-((v 1 : ℂ) - 1)) * hinv

private theorem wp_smul_eq_automorphyFactor_sq_mul (g : SL(2, ℤ)) (τ : ℍ) (v : V) :
    wp (g • τ) v = ((g 1 0 : ℂ) * τ + g 1 1) ^ 2 * wp τ (rm (v - ![0, 1]) g + ![0, 1]) := by
  have hm := sl2_lower_row_ne_zero g τ
  have key : ∀ x y : ℂ, 1 / (x / ((g 1 0 : ℂ) * τ + g 1 1) - 2 * (y / ((g 1 0 : ℂ) * τ + g 1 1))) ^ 2
      - 1 / (2 * (y / ((g 1 0 : ℂ) * τ + g 1 1))) ^ 2 =
      ((g 1 0 : ℂ) * τ + g 1 1) ^ 2 * (1 / (x - 2 * y) ^ 2 - 1 / (2 * y) ^ 2) := by
    intro x y
    rw [show x / ((g 1 0 : ℂ) * τ + g 1 1) - 2 * (y / ((g 1 0 : ℂ) * τ + g 1 1)) =
        (x - 2 * y) / ((g 1 0 : ℂ) * τ + g 1 1) by ring,
      show 2 * (y / ((g 1 0 : ℂ) * τ + g 1 1)) = (2 * y) / ((g 1 0 : ℂ) * τ + g 1 1) by ring,
      one_div_div_sq, one_div_div_sq]
    ring
  unfold wp
  simp only [periodCoord_smul_sub_one, smul_mul_add_eq_specialLinearIndexEquiv_div_for_lattice, key]
  rw [tsum_mul_left]
  congr 1
  exact (SpecialLinearIndexEquiv g).tsum_eq (fun k : Fin 2 → ℤ =>
    1 / (zz τ (rm (v - ![0, 1]) g + ![0, 1]) - 1 - 2 * ((τ : ℂ) * (k 0 : ℂ) + (k 1 : ℂ))) ^ 2
      - 1 / (2 * ((τ : ℂ) * (k 0 : ℂ) + (k 1 : ℂ))) ^ 2)

private def HalfPeriodResidue : Fin 3 → Fin 2 → ZMod 2 := ![![0, 1], ![1, 1], ![1, 0]]

private def HalfPeriodVector : Fin 3 → Fin 2 → ℤ := ![![0, -1], ![1, -1], ![1, 0]]

private theorem exists_perm_halfPeriodResidue : ∀ a b c d : ZMod 2, a * d - b * c = 1 → ∃ σ : Equiv.Perm (Fin 3),
    ∀ i, HalfPeriodResidue i 0 * a + HalfPeriodResidue i 1 * c = HalfPeriodResidue (σ i) 0 ∧
      HalfPeriodResidue i 0 * b + HalfPeriodResidue i 1 * d = HalfPeriodResidue (σ i) 1 := by
  decide

private theorem halfPeriodVector_cast : ∀ j k, (HalfPeriodVector j k : ZMod 2) = HalfPeriodResidue j k := by
  decide

private theorem ep_sub_eq_halfPeriodVector (j : Fin 3) : ep j - ![0, 1] = fun k => (HalfPeriodVector j k : ℝ) := by
  funext k
  fin_cases j <;> fin_cases k <;> simp [ep, HalfPeriodVector]

private theorem rowMul_intCast_eq_vecMul (w : Fin 2 → ℤ) (g : SL(2, ℤ)) :
    rm (fun k => (w k : ℝ)) g = fun k => (((w ᵥ* g.1) k : ℤ) : ℝ) := by
  funext k
  simp only [rm, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
  push_cast
  ring

private theorem wp_eq_weierstrassP_periodCoord (τ : ℍ) (u : V) : wp τ u = ℘[DoubledPeriodPair τ] (zz τ (u - ![0, 1])) := by
  rw [wp_eq, zz_map_sub]
  congr 1
  simp [zz]

private theorem weierstrassP_eq_of_lattice_two (τ : ℍ) (x y : V) (h : Lat 2 (x - y)) :
    ℘[DoubledPeriodPair τ] (zz τ x) = ℘[DoubledPeriodPair τ] (zz τ y) := by
  have hx : zz τ x = zz τ y + zz τ (x - y) := by rw [zz_map_sub]; ring
  rw [hx]
  exact PeriodPair.weierstrassP_add_coe (DoubledPeriodPair τ) (zz τ y) ⟨zz τ (x - y), (zz_mem_lattice_iff τ _).2 h⟩

theorem exists_perm_wp_smul_halfPeriod (g : SL(2, ℤ)) : ∃ σ : Equiv.Perm (Fin 3), ∀ τ : ℍ, ∃ μ : ℂ, μ ≠ 0 ∧
    ∀ i, wp (g • τ) (ep i) = μ * wp τ (ep (σ i)) := by
  have hdet : (g 0 0 : ZMod 2) * (g 1 1 : ZMod 2) - (g 0 1 : ZMod 2) * (g 1 0 : ZMod 2) = 1 := by
    have h := g.2
    rw [Matrix.det_fin_two] at h
    have h2 := congrArg (Int.cast : ℤ → ZMod 2) h
    push_cast at h2
    exact h2
  obtain ⟨σ, hσ⟩ := exists_perm_halfPeriodResidue _ _ _ _ hdet
  refine ⟨σ, fun τ => ⟨((g 1 0 : ℂ) * τ + g 1 1) ^ 2, pow_ne_zero 2 (sl2_lower_row_ne_zero g τ), fun i => ?_⟩⟩
  rw [wp_smul_eq_automorphyFactor_sq_mul, wp_eq_weierstrassP_periodCoord, wp_eq_weierstrassP_periodCoord, add_sub_cancel_right]
  congr 1
  apply weierstrassP_eq_of_lattice_two
  rw [ep_sub_eq_halfPeriodVector, ep_sub_eq_halfPeriodVector, rowMul_intCast_eq_vecMul]
  intro k
  have hk : (((HalfPeriodVector i ᵥ* g.1) k : ℤ) : ZMod 2) = (HalfPeriodVector (σ i) k : ZMod 2) := by
    rw [halfPeriodVector_cast]
    fin_cases k
    · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      push_cast
      rw [halfPeriodVector_cast, halfPeriodVector_cast]
      exact (hσ i).1
    · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      push_cast
      rw [halfPeriodVector_cast, halfPeriodVector_cast]
      exact (hσ i).2
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hk
  obtain ⟨n, hn⟩ := hk
  refine ⟨-n, ?_⟩
  simp only [Pi.sub_apply]
  have hn2 : HalfPeriodVector (σ i) k - (HalfPeriodVector i ᵥ* g.1) k = 2 * n := by
    rw [hn]; norm_num
  have hn' := congrArg (Int.cast : ℤ → ℝ) hn2
  push_cast at hn' ⊢
  linarith

end PadicSections.GrothendieckTeichmullerTheory.R
