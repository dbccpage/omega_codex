import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.EchelonForm
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.LiftReduction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.Decomposition
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.MaximumPrincipleStatement
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem pivotMaximumPrinciple_isAwayFromConstantTerms (h0 : L0) (hMx : MaximumPrincipleOffDiscs) : PivotMaximumPrinciple := by
  intro l _ Ω κ F _ _ _ _ b M k τ hG r X a ha h00 ε hε hp
  by_contra hcon
  push_neg at hcon
  obtain ⟨j0, n0, hj0⟩ := hcon
  obtain ⟨k', hk'⟩ := echelonSpanning_alg X a
  obtain ⟨⟨B, hB⟩, _⟩ := echelonSpanning_dec h0 X a
  haveI : FiniteDimensional ℚ_[l] k'.1 := k'.2
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hd : (0 : ℝ) < (Module.finrank ℚ_[l] k'.1 : ℝ) := by
    have : 0 < Module.finrank ℚ_[l] k'.1 := Module.finrank_pos
    exact_mod_cast this
  have hnorm : ∀ j n, X.e a j n ≠ 0 → ∃ z : ℤ,
      ‖X.e a j n‖ = (l : ℝ) ^ ((z : ℝ) / (Module.finrank ℚ_[l] k'.1 : ℝ)) :=
    fun j n hne => AxV_A_norm k' _ (hk' j n).choose_spec.2 hne
  have hne0 : X.e a j0 n0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hj0; linarith
  obtain ⟨z0, hz0⟩ := hnorm j0 n0 hne0
  obtain ⟨z1, ⟨j1, n1, hne1, hz1⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z : ℤ => ∃ j n, X.e a j n ≠ 0 ∧
      ‖X.e a j n‖ = (l : ℝ) ^ ((z : ℝ) / (Module.finrank ℚ_[l] k'.1 : ℝ)))
    ⟨⌈(Module.finrank ℚ_[l] k'.1 : ℝ) * Real.logb l B⌉, fun z ⟨j, n, hne, hz⟩ => by
      have hpos : 0 < ‖X.e a j n‖ := norm_pos_iff.mpr hne
      have hb : (l : ℝ) ^ ((z : ℝ) / (Module.finrank ℚ_[l] k'.1 : ℝ)) ≤ B := by rw [← hz]; exact hB j n
      have hBpos : 0 < B := lt_of_lt_of_le hpos (hB j n)
      have h3 := (Real.le_logb_iff_rpow_le hl hBpos).mpr hb
      rw [div_le_iff₀ hd, mul_comm] at h3
      exact Int.cast_le.mp (h3.trans (Int.le_ceil _))⟩
    ⟨z0, j0, n0, hne0, hz0⟩
  have hall : ∀ j n, ‖X.e a j n‖ ≤ ‖X.e a j1 n1‖ := by
    intro j n
    by_cases hne : X.e a j n = 0
    · rw [hne, norm_zero]; exact norm_nonneg _
    · obtain ⟨z, hz⟩ := hnorm j n hne
      rw [hz, hz1]
      exact Real.rpow_le_rpow_of_exponent_le hl.le
        (div_le_div_of_nonneg_right (by exact_mod_cast hmax z ⟨j, n, hne, hz⟩) hd.le)
  have hs : ε < ‖X.e a j1 n1‖ := lt_of_lt_of_le hj0 (hall j0 n0)
  obtain ⟨σ, hσ, -⟩ := hk' j1 n1
  have he' : ∀ j n, X.e (algebraMap Ω F σ⁻¹ * a) j n = b.j σ⁻¹ * X.e a j n :=
    fun j n => echelonSpanning_smul h0 X σ⁻¹ a j n
  have hnσ : ‖b.j σ⁻¹‖ = ‖X.e a j1 n1‖⁻¹ := by rw [map_inv₀, norm_inv, hσ]
  have hspos : 0 < ‖X.e a j1 n1‖ := by linarith
  have hle : ∀ j n, ‖X.e (algebraMap Ω F σ⁻¹ * a) j n‖ ≤ 1 := by
    intro j n
    rw [he', norm_mul, hnσ, inv_mul_le_iff₀ hspos, mul_one]
    exact hall j n
  have hA' : IsRegularOffDiscs X (algebraMap Ω F σ⁻¹ * a) := isRegularOffDiscs_smul X _ ha
  have hoff : ∀ p ∈ PivotSet X, ‖po (X.e (algebraMap Ω F σ⁻¹ * a)) p‖ < 1 := by
    intro p hp'
    show ‖X.e (algebraMap Ω F σ⁻¹ * a) p.1 (-(p.2 + 1))‖ < 1
    rw [he', norm_mul, hnσ, inv_mul_lt_iff₀ hspos, mul_one]
    exact lt_of_le_of_lt (hp p hp') hs
  have hallp := norm_polar_coeff_lt_one_of_pivots h0 X _ hA' hle hoff
  obtain ⟨c, hc⟩ := hMx l Ω κ F b M k τ hG r X _ hA' hle hallp
  have hc0 : ‖b.j c‖ < 1 := by
    have := hc 0 0
    rw [he', h00, mul_zero, if_pos rfl, zero_sub, norm_neg] at this
    exact this
  have h1 : ‖X.e (algebraMap Ω F σ⁻¹ * a) j1 n1‖ < 1 := by
    have := hc j1 n1
    split_ifs at this with hn
    · calc ‖X.e (algebraMap Ω F σ⁻¹ * a) j1 n1‖
          = ‖(X.e (algebraMap Ω F σ⁻¹ * a) j1 n1 - b.j c) + b.j c‖ := by rw [sub_add_cancel]
        _ ≤ max ‖X.e (algebraMap Ω F σ⁻¹ * a) j1 n1 - b.j c‖ ‖b.j c‖ := IsUltrametricDist.norm_add_le_max _ _
        _ < 1 := max_lt this hc0
    · simpa using this
  have h1' : ‖X.e (algebraMap Ω F σ⁻¹ * a) j1 n1‖ = 1 := by
    rw [he', norm_mul, hnσ]; exact inv_mul_cancel₀ hspos.ne'
  linarith

end PadicSections.G.LocalCurveModels
