import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Statement
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.LatticeDefs
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Lattice
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology PeriodPair

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem weierstrassP_div_of_lattice_scale (L L' : PeriodPair) (μ : ℂ) (hμ : μ ≠ 0)
    (h : ∀ x : ℂ, x ∈ L'.lattice ↔ μ * x ∈ L.lattice) (z : ℂ) :
    ℘[L'] (z / μ) = μ ^ 2 * ℘[L] z := by
  let e : L.lattice ≃ L'.lattice :=
    { toFun := fun l => ⟨μ⁻¹ * l, (h _).2 (by rw [← mul_assoc, mul_inv_cancel₀ hμ, one_mul]; exact l.2)⟩
      invFun := fun l => ⟨μ * l, (h _).1 l.2⟩
      left_inv := fun l => by ext; simp [← mul_assoc, mul_inv_cancel₀ hμ]
      right_inv := fun l => by ext; simp [← mul_assoc, inv_mul_cancel₀ hμ] }
  rw [weierstrassP, weierstrassP, ← e.tsum_eq, ← tsum_mul_left]
  congr 1
  funext l
  simp only [e, Equiv.coe_fn_mk]
  have h1 : z / μ - μ⁻¹ * (l : ℂ) = (z - l) / μ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have h2 : μ⁻¹ * (l : ℂ) = (l : ℂ) / μ := by rw [div_eq_mul_inv, mul_comm]
  rw [h1, h2]
  simp only [one_div, div_pow, inv_div, mul_sub]
  rw [div_eq_mul_inv, div_eq_mul_inv]

private lemma mem_Lt_smul_lattice_iff (g : SL(2, ℤ)) (τ : ℍ) (x : ℂ) :
    x ∈ (DoubledPeriodPair (g • τ)).lattice ↔ (((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ)) * x ∈ (DoubledPeriodPair τ).lattice := by
  set a : ℤ := g 0 0
  set b : ℤ := g 0 1
  set c : ℤ := g 1 0
  set d : ℤ := g 1 1
  have hdet : a * d - b * c = 1 := by
    have := g.2
    rw [Matrix.det_fin_two] at this
    exact this
  have hμ : (c : ℂ) * τ + d ≠ 0 := by
    intro h0
    have hc := coe_specialLinearGroup_apply g τ
    have him := (g • τ).im_pos
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at hc
    change (c : ℂ) * τ + d = 0 at h0
    rw [show (g 1 0 : ℂ) = c from rfl, show (g 1 1 : ℂ) = d from rfl, h0, div_zero] at hc
    rw [UpperHalfPlane.im, hc] at him
    simp at him
  have hg : ((g • τ : ℍ) : ℂ) = ((a : ℂ) * τ + b) / ((c : ℂ) * τ + d) := by
    rw [coe_specialLinearGroup_apply]
    simp [a, b, c, d]
  rw [mem_Lt_iff, mem_Lt_iff, hg]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨a * m + c * n, b * m + d * n, ?_⟩
    field_simp
    push_cast
    ring
  · rintro ⟨m, n, hmn⟩
    refine ⟨d * m - c * n, -b * m + a * n, ?_⟩
    have hdetC : (a : ℂ) * d - b * c = 1 := by exact_mod_cast hdet
    apply mul_left_cancel₀ hμ
    rw [hmn]
    have key : ((c : ℂ) * τ + d) * (2 * (((a : ℂ) * τ + b) / ((c : ℂ) * τ + d) * ((d * m - c * n : ℤ) : ℂ)
        + ((-b * m + a * n : ℤ) : ℂ))) = 2 * (((a : ℂ) * τ + b) * ((d * m - c * n : ℤ) : ℂ)
        + ((c : ℂ) * τ + d) * ((-b * m + a * n : ℤ) : ℂ)) := by
      field_simp
    rw [key]
    push_cast
    linear_combination (-2 * ((τ : ℂ) * m + n)) * hdetC

private lemma sl2_denom_ne_zero (g : SL(2, ℤ)) (τ : ℍ) : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
  intro h0
  have hc := coe_specialLinearGroup_apply g τ
  have him := (g • τ).im_pos
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at hc
  rw [h0, div_zero] at hc
  rw [UpperHalfPlane.im, hc] at him
  simp at him

private lemma coe_sl2_smul_eq_div (g : SL(2, ℤ)) (τ : ℍ) : ((g • τ : ℍ) : ℂ) =
    (((g 0 0 : ℤ) : ℂ) * τ + ((g 0 1 : ℤ) : ℂ)) / (((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ)) := by
  rw [coe_specialLinearGroup_apply]
  simp

theorem exists_wp_smul_eq_mul (g : SL(2, ℤ)) (τ : ℍ) (hg : G2 g) :
    ∃ j : ℂ, j ≠ 0 ∧ ∀ v, ¬ Pole v → wp (g • τ) v = j * wp τ (rm v g) := by
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℂ, μ = ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) := ⟨_, rfl⟩
  have hμ : μ ≠ 0 := by rw [hμdef]; exact sl2_denom_ne_zero g τ
  obtain ⟨k, hk⟩ := hg 1 0
  obtain ⟨k', hk'⟩ := hg 1 1
  simp only [Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), Matrix.one_apply_eq,
    sub_zero] at hk hk'
  have hmem : μ - 1 ∈ (DoubledPeriodPair τ).lattice := by
    rw [mem_Lt_iff]
    refine ⟨k, k', ?_⟩
    rw [hμdef, show g 1 1 = 2 * k' + 1 by omega, hk]
    push_cast
    ring
  refine ⟨μ ^ 2, pow_ne_zero 2 hμ, fun v _ => ?_⟩
  rw [wp_eq, wp_eq]
  have hz : zz ((g • τ : ℍ) : ℂ) v - 1 = (zz τ (rm v g) - μ) / μ := by
    rw [zz, coe_sl2_smul_eq_div, ← hμdef, zz]
    simp only [rm, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
    push_cast
    field_simp
    rw [hμdef]
    ring
  rw [hz, weierstrassP_div_of_lattice_scale (DoubledPeriodPair τ) (DoubledPeriodPair (g • τ)) μ hμ (by rw [hμdef]; exact mem_Lt_smul_lattice_iff g τ)]
  congr 1
  have hs : zz τ (rm v g) - μ = (zz τ (rm v g) - 1) - ((⟨μ - 1, hmem⟩ : (DoubledPeriodPair τ).lattice) : ℂ) := by
    simp only
    ring
  rw [hs, weierstrassP_sub_coe]

end PadicSections.GrothendieckTeichmullerTheory.R
