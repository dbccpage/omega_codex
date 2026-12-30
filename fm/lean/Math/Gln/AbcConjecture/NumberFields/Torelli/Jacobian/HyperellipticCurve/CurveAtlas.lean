import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve.ChartTransition
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve.ChartInfinity

noncomputable section

namespace AbcNumberFields.Torelli.Abel.CurveAtlas

open scoped Manifold
open Complex Set Filter Topology OnePoint AbcNumberFields.Torelli.Abel.OddHyperelliptic AbcNumberFields.Torelli.Abel.ChartAway
  AbcNumberFields.Torelli.Abel.ChartBranch AbcNumberFields.Torelli.Abel.ChartInfinity AbcNumberFields.Torelli.Abel.ChartTransition

variable {g : ℕ}

theorem pow_eq_one_of_coordY (p : affine g) (h : p.1.2 = 0) : p.1.1 ^ (2 * g + 1) = 1 := by
  have := eq_of_coord p
  rw [h] at this
  linear_combination -this

def chartOf : Points g → OpenPartialHomeomorph (Points g) ℂ :=
  OnePoint.rec (chartInfinity g) fun p =>
    if h : p.1.2 = 0 then chartBranch g p.1.1 (pow_eq_one_of_coordY p h) else chartAway g p.1.2 h

theorem chartOf_infty : chartOf (∞ : Points g) = chartInfinity g := rfl

theorem chartOf_coe (p : affine g) : chartOf (p : Points g) =
    if h : p.1.2 = 0 then chartBranch g p.1.1 (pow_eq_one_of_coordY p h) else chartAway g p.1.2 h := rfl

theorem mem_chartOf_source (P : Points g) : P ∈ (chartOf P).source := by
  induction P using OnePoint.rec with
  | infty => rw [chartOf_infty]; exact infty_mem_source.1
  | coe p =>
    by_cases h : p.1.2 = 0
    · simp only [chartOf_coe, h, ↓reduceDIte]
      have h0 : (0 : ℂ) ^ 2 = p.1.1 ^ (2 * g + 1) - 1 := by rw [← h]; exact eq_of_coord p
      have := center_mem_source (pow_eq_one_of_coordY p h) h0
      convert this using 1
      exact (coe_eq_point p h0).mpr ⟨rfl, h⟩
    · simp only [chartOf_coe, h, ↓reduceDIte]
      exact mem_source_self h p rfl

theorem isAlgebraic_chartInfinity :
    IsAlgebraic (chartInfinity g) fun x y => x ^ g * rootAtInfinity g x / y where
  analyticAt_x z _ hne := by
    have hz : z ≠ 0 := by rintro rfl; exact hne inverse_zero
    exact analyticAt_coordX_symm hz
  analyticAt_y z hz hne := by
    have hz0 : z ≠ 0 := by rintro rfl; exact hne inverse_zero
    exact analyticAt_coordY_symm hz0 hz
  apply P _ hne := by
    induction P using OnePoint.rec with
    | infty => exact absurd rfl hne
    | coe p => exact coordinate_coe p
  analyticAt_expr X Y w hX hY := by
    rintro ⟨h, hmem⟩
    have hx : 4 < ‖X w‖ := by
      rcases hmem with hm | hm
      · exact absurd hm (OnePoint.coe_ne_infty _)
      · exact hm
    exact analyticAt_coordinate hX hY hx (coordY_ne_zero_of_mem hmem (OnePoint.coe_ne_infty _)).1

theorem exists_isAlgebraic (P : Points g) : ∃ G, IsAlgebraic (chartOf P) G := by
  induction P using OnePoint.rec with
  | infty => rw [chartOf_infty]; exact ⟨_, isAlgebraic_chartInfinity⟩
  | coe p =>
    by_cases h : p.1.2 = 0
    · simp only [chartOf_coe, h, ↓reduceDIte]; exact ⟨_, isAlgebraic_chartBranch _⟩
    · simp only [chartOf_coe, h, ↓reduceDIte]; exact ⟨_, isAlgebraic_chartAway h⟩

theorem eq_infty_of_infty_mem (P : Points g) (h : (∞ : Points g) ∈ (chartOf P).source) : P = ∞ := by
  induction P using OnePoint.rec with
  | infty => rfl
  | coe p =>
    by_cases hy : p.1.2 = 0
    · simp only [chartOf_coe, hy, ↓reduceDIte] at h
      exact absurd rfl h.1
    · simp only [chartOf_coe, hy, ↓reduceDIte] at h
      exact absurd rfl h.1

theorem eq_infty_of_symm_eq (P : Points g) {z : ℂ} (hz : z ∈ (chartOf P).target)
    (h : (chartOf P).symm z = ∞) : P = ∞ :=
  eq_infty_of_infty_mem P (h ▸ (chartOf P).map_target hz)

def chartedSpace (g : ℕ) : ChartedSpace ℂ (Points g) where
  atlas := range chartOf
  chartAt := chartOf
  mem_chart_source := mem_chartOf_source
  chart_mem_atlas P := ⟨P, rfl⟩

theorem analyticAt_chartOf_transition (P Q : Points g) {z : ℂ} (hz : z ∈ (chartOf P).target)
    (hz' : (chartOf P).symm z ∈ (chartOf Q).source) :
    AnalyticAt ℂ (fun v => chartOf Q ((chartOf P).symm v)) z := by
  by_cases hinf : (chartOf P).symm z = ∞
  · have hP := eq_infty_of_symm_eq P hz hinf
    have hQ := eq_infty_of_infty_mem Q (hinf ▸ hz')
    subst hP hQ
    refine analyticAt_id.congr ?_
    filter_upwards [(chartOf (∞ : Points g)).open_target.mem_nhds hz] with v hv
    exact ((chartOf (∞ : Points g)).right_inv hv).symm
  · obtain ⟨G, hG⟩ := exists_isAlgebraic P
    obtain ⟨G', hG'⟩ := exists_isAlgebraic Q
    exact analyticAt_transition hG hG' hz hz' hinf

attribute [local instance] chartedSpace

open scoped ContDiff in
theorem isManifold (g : ℕ) : IsManifold 𝓘(ℂ) ω (Points g) := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨P, rfl⟩ := he
  obtain ⟨Q, rfl⟩ := he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ, preimage_id,
    Function.id_comp, Function.comp_id]
  refine AnalyticOnNhd.contDiffOn_of_completeSpace fun z hz => ?_
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hz
  exact analyticAt_chartOf_transition P Q hz.1 hz.2

end AbcNumberFields.Torelli.Abel.CurveAtlas
