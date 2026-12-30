import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Uniqueness.FunctionalOfConvolution

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniquenessOpenCellFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem TT_sub (L : List CharacterEntry) (φ φ' : GL (Fin n) 𝕜 → ℂ) (β : (Fin n → 𝕜) → ℂ) : TT L φ β - TT L φ' β = TT L (φ - φ') β := by
  funext g
  simp only [Pi.sub_apply, TT]
  split_ifs
  · simp
  · ring

theorem one_le_normWeight₂ (y : Fin n → 𝕜) : 1 ≤ nx y := by
  unfold nx
  have : 0 ≤ ∑ i, ‖y i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  linarith

theorem norm_le_normWeight (y : Fin n → 𝕜) : ‖y‖ ≤ nx y := by
  refine (pi_norm_le_iff_of_nonneg (by linarith [one_le_normWeight₂ y])).2 fun i => ?_
  have h1 : ‖y i‖ ^ 2 ≤ ∑ i, ‖y i‖ ^ 2 := Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  unfold nx
  nlinarith [sq_nonneg (‖y i‖ - 1)]

theorem polynomial_mul_decay_le (A C₁ C K0 t p : ℝ) (r : ℕ) (ht : 1 ≤ t) (hp : 0 ≤ p) (hpt : p ≤ t) :
    A * (1 + p) ^ r * (C₁ * (C * t ^ (-(K0 + r)))) ≤ |A| * 2 ^ r * |C₁ * C| * (t ^ (-K0) * (1 + p)) := by
  have t0 : 0 < t := by linarith
  have e1 : t ^ r * t ^ (-(K0 + r)) = t ^ (-K0) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add t0]; congr 1; ring
  have q0 : 0 ≤ t ^ (-(K0 + r)) := (Real.rpow_pos_of_pos t0 _).le
  have q1 : 0 ≤ t ^ (-K0) := (Real.rpow_pos_of_pos t0 _).le
  have e2 : (1 + p) ^ r ≤ 2 ^ r * t ^ r := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) r
  calc A * (1 + p) ^ r * (C₁ * (C * t ^ (-(K0 + r)))) ≤ |A * (1 + p) ^ r * (C₁ * (C * t ^ (-(K0 + r))))| := le_abs_self _
    _ = |A| * |C₁ * C| * t ^ (-(K0 + r)) * (1 + p) ^ r := by
      rw [← mul_assoc C₁, abs_mul, abs_mul, abs_mul (C₁ * C), abs_of_nonneg q0, abs_of_nonneg (by positivity : 0 ≤ (1 + p) ^ r)]; ring
    _ ≤ |A| * |C₁ * C| * t ^ (-(K0 + r)) * (2 ^ r * t ^ r) := mul_le_mul_of_nonneg_left e2 (by positivity)
    _ = |A| * 2 ^ r * |C₁ * C| * (t ^ (-K0) * 1) := by rw [← e1]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) q1) (by positivity)

theorem convolution_apply_eq_integral (cell : St_cell) (rs : St_res) [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] {L : List CharacterEntry} {F : GL (Fin (n + 1)) 𝕜 → ℂ} (hF : F ∈ NormalisedPrincipalSeries L)
    (hv : ∀ g, vv 0 g = 0 → F g = 0) {β : (Fin n → 𝕜) → ℂ} (hβ : IsSmoothCompactlySupported β) (g : GL (Fin (n + 1)) 𝕜) :
    cv μ F (fun z => β (-z)) g = ∫ y, TT L (JacquetFunctionals.res F y) β (g * ur (-y)) ∂Measure.pi fun _ => μ := by
  have e : ∀ y, TT L (JacquetFunctionals.res F y) β (g * ur (-y)) = TT L (JacquetFunctionals.res F y) (fun x => β (x + -y)) g := fun y =>
    congrFun ((cell 𝕜 n L _ ((rs 𝕜 n L y).1 F hF) β hβ).2.2.2 (-y)) g
  simp only [e, cv]
  by_cases h0 : g.val (Fin.last n) 0 = 0
  · simp only [convolution_eq_zero_of_corner_eq_zero _ _ _ g h0, integral_zero]
    have : ∀ z, F (g * ur z) = 0 := fun z => hv _ (by rw [vv, BigCellInducedSection.mul_rowUnipotent_apply_zero, h0]; simp [cc])
    simp [this]
  · simp only [extension_restriction_apply hF g h0]
    rw [← integral_sub_right_eq_self (fun z => F (g * ur z) * β (-z)) (cx g)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    congr 2
    abel

end GeneralLinearForms.Proofs₂.UniquenessOpenCellFormula
