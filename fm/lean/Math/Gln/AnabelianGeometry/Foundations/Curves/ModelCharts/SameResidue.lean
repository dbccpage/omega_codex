import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.FiniteBadPlaces
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.UniformTraces
noncomputable section
open Classical Filter Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXS1
theorem legendre_nonsingular_zero_zero {K : Type} [Field K] (a : K) (ha : a ≠ 0) : (LegendreAffineCurve a).Nonsingular 0 0 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨by simp [LegendreAffineCurve, WeierstrassCurve.Affine.equation_iff], Or.inl ?_⟩
  simp [LegendreAffineCurve]
  exact ha
theorem constantPoint_zero {K L : Type} [Field K] [Field L] [Algebra K L] (a : K) : ct a (0 : Pt a) = (0 : PtL a L) := by
  unfold ct im
  rw [dif_neg]
  rintro ⟨P', x, y, x', y', ⟨h, hP⟩, -⟩
  cases hP
theorem constPoint_zeroZero_ne_zero {K L : Type} [Field K] [Field L] [Algebra K L] (a : K) (ha : a ≠ 0) :
    ct a (WeierstrassCurve.Affine.Point.some 0 0 (legendre_nonsingular_zero_zero a ha)) ≠ (0 : PtL a L) := by
  have ha' : algebraMap K L a ≠ 0 := by simpa using ha
  have hc1 : HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some 0 0 (legendre_nonsingular_zero_zero a ha)) (0 : K) 0 := by unfold HasAffineCoordinates₂; exact ⟨_, rfl⟩
  have hc2 : HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some 0 0 (legendre_nonsingular_zero_zero _ ha') : PtL a L) (0 : L) 0 := by unfold HasAffineCoordinates₂; exact ⟨_, rfl⟩
  have hex : ∃ P' : PtL a L, ∃ x y x' y', HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some 0 0 (legendre_nonsingular_zero_zero a ha)) x y ∧
      algebraMap K L x = x' ∧ algebraMap K L y = y' ∧ HasAffineCoordinates₂ P' x' y' := ⟨_, 0, 0, 0, 0, hc1, map_zero _, map_zero _, hc2⟩
  unfold ct im
  rw [dif_pos hex]
  obtain ⟨x, y, x', y', -, -, -, h, hP⟩ := hex.choose_spec
  rw [hP]
  intro h0
  cases h0
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem red_eq_of_red_eq_of_same_part (M M' : GaussModel b F) (i : Fin M.n) (i₀ : Fin M'.n) (hi₀ : M'.V i₀ = M.V i) (x x₀ : F) (hx : x ∈ M.V i) (hx₀ : x₀ ∈ M.V i)
    (h : M'.red i₀ x = M'.red i₀ x₀) : M.red i x = M.red i x₀ := by
  have hx' : x ∈ M'.V i₀ := hi₀ ▸ hx
  have hx₀' : x₀ ∈ M'.V i₀ := hi₀ ▸ hx₀
  rw [red_eq_residue_of_mem₃ M' i₀ x hx', red_eq_residue_of_mem₃ M' i₀ x₀ hx₀'] at h
  have hd : M'.R i₀ ⟨x - x₀, (M'.V i₀).sub_mem hx' hx₀'⟩ = 0 := by
    rw [show (⟨x - x₀, (M'.V i₀).sub_mem hx' hx₀'⟩ : M'.V i₀) = ⟨x, hx'⟩ - ⟨x₀, hx₀'⟩ from rfl, map_sub, h, sub_self]
  have hnu : ¬ IsUnit (⟨x - x₀, (M'.V i₀).sub_mem hx' hx₀'⟩ : M'.V i₀) := fun hu => (hu.map (M'.R i₀)).ne_zero hd
  have hv : (M'.V i₀).valuation (x - x₀) < 1 := by
    refine lt_of_le_of_ne (((M'.V i₀).valuation_le_one_iff _).2 ((M'.V i₀).sub_mem hx' hx₀')) fun h1 => hnu ?_
    exact ((M'.V i₀).valuation_eq_one_iff _).2 h1
  rw [hi₀] at hv
  have hnu' : ¬ IsUnit (⟨x - x₀, (M.V i).sub_mem hx hx₀⟩ : M.V i) := fun hu =>
    (ne_of_lt hv) (((M.V i).valuation_eq_one_iff _).1 hu)
  have := (M.rd i).2.1
  have hz : M.R i ⟨x - x₀, (M.V i).sub_mem hx hx₀⟩ = 0 := by
    by_contra hc
    exact hnu' (isUnit_of_map_unit (M.R i) _ (isUnit_iff_ne_zero.2 hc))
  rw [red_eq_residue_of_mem₃ M i x hx, red_eq_residue_of_mem₃ M i x₀ hx₀]
  rw [show (⟨x - x₀, (M.V i).sub_mem hx hx₀⟩ : M.V i) = ⟨x, hx⟩ - ⟨x₀, hx₀⟩ from rfl, map_sub, sub_eq_zero] at hz
  exact hz
end PXS1
theorem translateLiftsOnParts_holds (h0 : M0) (h1 : M1) (h2 : M2) (h3 : M3) (h5 : M5) (h6 : M6) (h7 : M7) : TranslateLiftsOnParts := by
  intro l _ Ω κ F _ _ _ _ b k τ a ε M r E _ _ p q i v hA hS hff
  obtain ⟨M', hLe, hcom⟩ := exists_dominating_gaussModel h0 h5 h7 (k := k) M p q hff
  have ha0 : a ≠ 0 := hS.1.2.1
  have hex : ∃ c : Pt a, v + ct a c ≠ 0 := by
    by_cases hv : v = 0
    · refine ⟨WeierstrassCurve.Affine.Point.some 0 0 (legendre_nonsingular_zero_zero a ha0), ?_⟩
      rw [hv, zero_add]
      exact constPoint_zeroZero_ne_zero a ha0
    · exact ⟨0, by rw [constantPoint_zero, add_zero]; exact hv⟩
  obtain ⟨c, hc⟩ := hex
  obtain ⟨X, Y, hXY, hw⟩ : ∃ X Y h, v + ct a c = WeierstrassCurve.Affine.Point.some X Y h := by
    revert hc
    generalize v + ct a c = w
    intro hc
    cases w with
    | zero => exact absurd rfl hc
    | some X Y h => exact ⟨X, Y, h, rfl⟩
  obtain ⟨⟨x₀, hx₀⟩, ex⟩ := (M.rd i).2.2.1 X
  obtain ⟨⟨y₀, hy₀⟩, ey⟩ := (M.rd i).2.2.1 Y
  obtain ⟨i₀, hi₀⟩ := hLe ⟨i, rfl⟩
  obtain ⟨x, y, hV, hxr, hyr, jumpPattern_of_ne⟩ := exists_lift_pair_red_eq_zero_off_part h1 h2 h3 h6 M' i₀ (M'.red i₀ x₀) (M'.red i₀ y₀)
  have hxi : x ∈ M.V i := hi₀ ▸ (hV i₀).1
  have hyi : y ∈ M.V i := hi₀ ▸ (hV i₀).2
  have rx : M.red i x = X := by rw [red_eq_of_red_eq_of_same_part M M' i i₀ hi₀ x x₀ hxi hx₀ hxr, red_eq_residue_of_mem₃ M i x₀ hx₀, ex]
  have ry : M.red i y = Y := by rw [red_eq_of_red_eq_of_same_part M M' i i₀ hi₀ y y₀ hyi hy₀ hyr, red_eq_residue_of_mem₃ M i y₀ hy₀, ey]
  have hCo0 : HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some 0 0 (legendre_nonsingular_zero_zero a ha0)) (0 : κ) 0 := by unfold HasAffineCoordinates₂; exact ⟨_, rfl⟩
  have hLt : M.LiftsAffineCoordinates a i (v + ct a c) x y := by
    refine ⟨hxi, hyi, ?_⟩
    rw [rx, ry, hw]
    unfold HasAffineCoordinates₂
    exact ⟨hXY, rfl⟩
  refine ⟨c, M', x, y, 0, 0, hLt, hLe, hcom, hV, ⟨_, hCo0⟩, fun i' hi' => ?_⟩
  have hne : i' ≠ i₀ := fun h => hi' (by rw [h]; exact hi₀)
  rw [(jumpPattern_of_ne i' hne).1, (jumpPattern_of_ne i' hne).2, map_zero]
  exact ⟨rfl, rfl⟩
end PadicSections.G.LocalCurveModels
