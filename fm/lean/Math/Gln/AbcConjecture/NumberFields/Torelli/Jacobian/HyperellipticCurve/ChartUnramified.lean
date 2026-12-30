import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve.Sector
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve.Compactification

noncomputable section

namespace AbcNumberFields.Torelli.Abel.ChartAway

open Complex Set Filter Topology OnePoint AbcNumberFields.Torelli.Abel.Sector AbcNumberFields.Torelli.Abel.OddHyperelliptic

variable {g : ℕ}

def branch (g : ℕ) (c x : ℂ) : ℂ := c * ((x ^ (2 * g + 1) - 1) / c ^ 2) ^ (((2 : ℕ) : ℂ)⁻¹)

theorem branch_sq {c : ℂ} (hc : c ≠ 0) (x : ℂ) : branch g c x ^ 2 = x ^ (2 * g + 1) - 1 := by
  rw [branch, mul_pow, pow_root two_ne_zero]
  field_simp

theorem branch_eq {c : ℂ} (hc : c ≠ 0) (p : affine g) (hp : p.1.2 / c ∈ sector 2) : branch g c p.1.1 = p.1.2 := by
  have h := root_pow two_ne_zero hp
  rw [div_pow, eq_of_coord p] at h
  rw [branch, h]
  field_simp

def chartAway (g : ℕ) (c : ℂ) (hc : c ≠ 0) : OpenPartialHomeomorph (Points g) ℂ where
  toFun := coordX
  invFun x := point x (branch g c x) (branch_sq hc x)
  source := {P | P ≠ ∞ ∧ coordY P / c ∈ sector 2}
  target := {x | (x ^ (2 * g + 1) - 1) / c ^ 2 ∈ slitPlane}
  map_source' := by
    rintro P ⟨hP, hs⟩
    induction P using OnePoint.rec with
    | infty => exact absurd rfl hP
    | coe p =>
      have h := pow_mem_slitPlane two_ne_zero hs
      rwa [coordY_coe, div_pow, eq_of_coord p] at h
  map_target' := by
    intro x hx
    refine ⟨OnePoint.coe_ne_infty _, ?_⟩
    rw [coordY_point, branch, mul_div_cancel_left₀ _ hc]
    exact root_mem_sector two_ne_zero hx
  left_inv' := by
    rintro P ⟨hP, hs⟩
    induction P using OnePoint.rec with
    | infty => exact absurd rfl hP
    | coe p =>
      rw [coordY_coe] at hs
      exact ((coe_eq_point p _).mpr ⟨rfl, (branch_eq hc p hs).symm⟩).symm
  right_inv' := fun x _ => coordX_point _ _ _
  open_source := by
    rw [isOpen_iff_of_notMem (fun h => h.1 rfl)]
    have : ((↑) : affine g → Points g) ⁻¹' {P | P ≠ ∞ ∧ coordY P / c ∈ sector 2} =
        (fun p : affine g => p.1.2 / c) ⁻¹' sector 2 := by
      ext p; simp [OnePoint.coe_ne_infty, coordY_coe]
    rw [this]
    exact (isOpen_sector 2).preimage (by fun_prop)
  open_target := by
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    exact isOpen_slitPlane.preimage (by fun_prop)
  continuousOn_toFun := by
    rintro P ⟨hP, -⟩
    induction P using OnePoint.rec with
    | infty => exact absurd rfl hP
    | coe p =>
      exact (OnePoint.continuousAt_coe.mpr (continuous_fst (g := g)).continuousAt).continuousWithinAt
  continuousOn_invFun := by
    intro x hx
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    have hb : ContinuousAt (branch g c) x :=
      continuousAt_const.mul (ContinuousAt.cpow (by fun_prop) continuousAt_const hx)
    have hm : ContinuousAt (fun x => (⟨(x, branch g c x), branch_sq hc x⟩ : affine g)) x :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (continuousAt_id.prodMk hb)
    exact (OnePoint.continuous_coe.continuousAt.comp hm).continuousWithinAt

theorem chartAway_apply {c : ℂ} (hc : c ≠ 0) (P : Points g) : chartAway g c hc P = coordX P := rfl

theorem chartAway_symm_apply {c : ℂ} (hc : c ≠ 0) (x : ℂ) :
    (chartAway g c hc).symm x = point x (branch g c x) (branch_sq hc x) := rfl

theorem mem_source_self {c : ℂ} (hc : c ≠ 0) (p : affine g) (hp : p.1.2 = c) :
    (p : Points g) ∈ (chartAway g c hc).source := by
  refine ⟨OnePoint.coe_ne_infty _, ?_⟩
  rw [coordY_coe, hp, div_self hc]
  exact ⟨by simp [slitPlane], by simp [Real.pi_pos]⟩

theorem coordX_symm {c : ℂ} (hc : c ≠ 0) (x : ℂ) : coordX ((chartAway g c hc).symm x) = x := rfl

theorem coordY_symm {c : ℂ} (hc : c ≠ 0) (x : ℂ) : coordY ((chartAway g c hc).symm x) = branch g c x := rfl

theorem analyticAt_branch {c : ℂ} (hc : c ≠ 0) {x : ℂ} (hx : x ∈ (chartAway g c hc).target) :
    AnalyticAt ℂ (branch g c) x :=
  analyticAt_const.mul ((AnalyticAt.cpow (by fun_prop) analyticAt_const hx))

theorem branch_ne_zero {c : ℂ} (hc : c ≠ 0) {x : ℂ} (hx : x ∈ (chartAway g c hc).target) : branch g c x ≠ 0 := by
  have h := ((chartAway g c hc).map_target hx).2
  rw [coordY_symm] at h
  intro h0
  rw [h0, zero_div] at h
  exact slitPlane_ne_zero h.1 rfl

end AbcNumberFields.Torelli.Abel.ChartAway
