import Gln.AutomorphicForms.GeneralLinear.NumberFields.Assembly.GaussianField.UnconditionalSteps
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Lemmas

open Filter Topology Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder

namespace GeneralLinearForms.NoTransfers.Rank
open GeneralLinearForms.LanglandsGroupStatements
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]

theorem integrable {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E] {f : G → E} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (.of_compactSpace f)

theorem entry {d : ℕ} (σ : Param G d) (i j : Fin d) : Continuous fun g => (σ g).val i j :=
  (continuous_subtype_val.comp σ.continuous).matrix_elem i j

theorem schur [μ.IsMulLeftInvariant] {d : ℕ} (σ : Param G d) (s : Schur σ) : ∫ g, (σ g).val.trace ∂μ = 0 ∨ ∀ g, (σ g).val = 1 := by
  let A : Matrix (Fin d) (Fin d) ℂ := of fun i j => ∫ g, (σ g).val i j ∂μ
  have l (h : G) : (σ h).val * A = A := by
    ext i j
    rw [mul_apply]
    simp only [A, of_apply, ← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ => (integrable μ (entry σ k j)).const_mul _, ← integral_mul_left_eq_self (fun g => (σ g).val i j) h]
    simp only [map_mul, Submonoid.coe_mul, mul_apply]
  have r (h : G) : Aᴴ * (σ h).val = Aᴴ := by
    have := congrArg conjTranspose (l h⁻¹)
    rwa [map_inv, conjTranspose_mul, show ((σ h)⁻¹).val = (σ h).valᴴ from rfl, conjTranspose_conjTranspose] at this
  obtain ⟨c, hc⟩ := s.2 (A * Aᴴ) fun g => by rw [Commute, SemiconjBy, mul_assoc, r, ← mul_assoc, l]
  obtain rfl | c0 := eq_or_ne c 0
  · rw [zero_smul, self_mul_conjTranspose_eq_zero] at hc
    refine .inl ?_
    simp only [trace, diag]
    rw [integral_finsetSum _ fun k _ => integrable μ (entry σ k k)]
    exact Finset.sum_eq_zero fun k _ => congrFun (congrFun hc k) k
  · refine .inr fun g => smul_right_injective _ c0 ?_
    have := congrArg (· * Aᴴ) (l g)
    simpa only [mul_assoc, hc, mul_smul_comm, mul_one] using this

theorem le_of_moments [μ.IsOpenPosMeasure] {y : G → ℝ} (cy : Continuous y) (y0 : ∀ g, 0 ≤ y g) {c : ℝ} (c0 : 0 ≤ c) (h : ∀ j : ℕ, ∫ g, y g ^ j ∂μ ≤ c ^ j) (g : G) :
    y g ≤ c := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => not_lt.1 fun lt => ?_
  have b0 : 0 < b := c0.trans_lt hb
  have p : 0 < μ.real {x | b < y x} := ENNReal.toReal_pos ((isOpen_lt continuous_const cy).measure_ne_zero μ ⟨g, lt⟩) (measure_ne_top _ _)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one p ((div_lt_one b0).2 hb)
  have m := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun x => y x ^ j) (.of_forall fun x => pow_nonneg (y0 x) j) (integrable μ (cy.pow j)) (b ^ j)
  have s : μ.real {x | b < y x} ≤ μ.real {x | b ^ j ≤ y x ^ j} := measureReal_mono fun x hx => pow_le_pow_left₀ b0.le (le_of_lt hx) j
  rw [div_pow, div_lt_iff₀' (pow_pos b0 j)] at hj
  have := mul_le_mul_of_nonneg_left s (pow_pos b0 j).le
  linarith [h j]

end GeneralLinearForms.NoTransfers.Rank
