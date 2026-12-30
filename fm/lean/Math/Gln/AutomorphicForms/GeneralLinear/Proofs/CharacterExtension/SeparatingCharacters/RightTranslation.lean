import Gln.AutomorphicForms.GeneralLinear.Proofs.CharacterExtension.SeparatingCharacters.DoubleCommutant

open Filter Complex Set MeasureTheory
open scoped Classical Topology NNReal ENNReal ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.SeparatingCharacters₂

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

def U (h : G) : C(G, ℂ) →L[ℂ] C(G, ℂ) := ContinuousMap.compCLM ℂ ℂ ⟨(· * h), continuous_mul_const h⟩

theorem U_apply (h : G) (f : C(G, ℂ)) (x : G) : U h f x = f (x * h) := rfl

theorem U_mul (h h' : G) : U h * U h' = U (h * h') := by
  ext f x
  show f (x * h * h') = f (x * (h * h'))
  rw [mul_assoc]

theorem U_one : U (1 : G) = 1 := by
  ext f x
  show f (x * 1) = f x
  rw [mul_one]

theorem U_comm (h h' : G) : U h * U h' = U h' * U h := by rw [U_mul, U_mul, mul_comm]

theorem U_norm (h : G) (f : C(G, ℂ)) : ‖U h f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun x => f.norm_coe_le_norm _

theorem U_cont (f : C(G, ℂ)) : Continuous fun h : G => U h f := by
  let F : C(G × G, ℂ) := ⟨fun p => f (p.2 * p.1), by fun_prop⟩
  exact F.curry.continuous

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

theorem intg (φ u : C(G, ℂ)) : Integrable (fun y => φ y • U y u) μ :=
  (φ.continuous.smul (U_cont u)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def AA : C(G, ℂ) →L[ℂ] C(G, ℂ) →L[ℂ] C(G, ℂ) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ (fun φ u : C(G, ℂ) => ∫ y, φ y • U y u ∂μ)
    (fun φ φ' u => by
      simp only [ContinuousMap.add_apply, add_smul]
      exact integral_add (intg μ φ u) (intg μ φ' u))
    (fun c φ u => by
      simp only [ContinuousMap.smul_apply, smul_assoc]
      exact integral_smul c _)
    (fun φ u u' => by
      simp only [map_add, smul_add]
      exact integral_add (intg μ φ u) (intg μ φ u'))
    (fun c φ u => by
      simp only [map_smul]
      rw [← integral_smul]
      congr 1
      funext y
      rw [smul_comm])) (μ.real univ) (fun φ u => by
      show ‖∫ y, φ y • U y u ∂μ‖ ≤ _
      refine (norm_integral_le_of_norm_le_const (C := ‖φ‖ * ‖u‖) (Eventually.of_forall fun y => ?_)).trans (le_of_eq (by ring))
      rw [norm_smul]
      exact mul_le_mul (φ.norm_coe_le_norm y) (U_norm y u) (norm_nonneg _) (norm_nonneg _))

theorem averagingOperator_apply (φ u : C(G, ℂ)) : AA μ φ u = ∫ y, φ y • U y u ∂μ := rfl

theorem clm_AA_eq_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (L : C(G, ℂ) →L[ℂ] E) (φ u : C(G, ℂ)) :
    L (AA μ φ u) = ∫ y, φ y • L (U y u) ∂μ := by
  rw [averagingOperator_apply, ← L.integral_comp_comm (intg μ φ u)]
  simp only [map_smul]

theorem AA_apply_eq_integral (φ u : C(G, ℂ)) (x : G) : AA μ φ u x = ∫ y, φ y * u (x * y) ∂μ := by
  have := clm_AA_eq_integral μ (ContinuousMap.evalCLM ℂ x) φ u
  simpa [U_apply] using this

theorem AA_mul_U_comm (φ : C(G, ℂ)) (h : G) : AA μ φ * U h = U h * AA μ φ := by
  ext1 u
  show AA μ φ (U h u) = U h (AA μ φ u)
  rw [clm_AA_eq_integral μ (U h) φ u, averagingOperator_apply]
  congr 1
  funext y
  have : U y (U h u) = U h (U y u) := congrArg (fun T : C(G, ℂ) →L[ℂ] C(G, ℂ) => T u) (U_comm y h)
  rw [this]

theorem translate_mul_averagingOperator (φ : C(G, ℂ)) (h : G) : U h * AA μ φ = AA μ (U h⁻¹ φ) := by
  ext1 u
  show U h (AA μ φ u) = AA μ (U h⁻¹ φ) u
  rw [clm_AA_eq_integral μ (U h) φ u, averagingOperator_apply]
  have h1 := integral_mul_left_eq_self (μ := μ) (fun y => (U h⁻¹ φ) y • U y u) h
  rw [← h1]
  congr 1
  funext y
  have e1 : (U h⁻¹ φ) (h * y) = φ y := by
    rw [U_apply]; congr 1
    rw [mul_comm h y, mul_assoc, mul_inv_cancel, mul_one]
  have e2 : U (h * y) u = U h (U y u) := (congrArg (fun T : C(G, ℂ) →L[ℂ] C(G, ℂ) => T u) (U_mul h y)).symm
  rw [e1, e2]

end GeneralLinearForms.Proofs₂.SeparatingCharacters₂
