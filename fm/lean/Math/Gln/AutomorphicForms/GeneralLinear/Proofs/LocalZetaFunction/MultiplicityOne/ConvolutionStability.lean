import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.MultiplicityOne.Smoothing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section

namespace GeneralLinearForms.Proofs₂.MultiplicityOneSmoothVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.Proofs₂.SmoothVectorSmoothing

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem localEmbedding_commute_of_component_eq_one₂ (C : AdelicGLComponentProperties k n) (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) (z : G k n) (hz : gv v z = 1) : finitePlaceEmbedding v x * z = z * finitePlaceEmbedding v x := by
  obtain ⟨h1, h2, h3⟩ := C.jF v x
  refine C.ext _ _ (by rw [map_mul, map_mul, h1, one_mul, mul_one]) fun u => ?_
  by_cases hu : u = v
  · subst hu; rw [map_mul, map_mul, hz, one_mul, mul_one]
  · rw [map_mul, map_mul, h3 u hu, one_mul, mul_one]

theorem exists_component_eq_one_translate_eq (C : AdelicGLComponentProperties k n) (v : Pl k) (t : v.adicCompletion k) (F : G k n → ℂ) (hF : LocalZetaFunction.HasLevelAlong v (finitePlaceEmbedding v) t F) (y : G k n) (hy : gv v y ∈ LocalZetaFunction.PrincipalCongruenceSubgroup₉ v n t) :
    ∃ y₀, gv v y₀ = 1 ∧ ∀ h, F (h * y) = F (h * y₀) := by
  refine ⟨y * (finitePlaceEmbedding v (gv v y))⁻¹, by rw [map_mul, map_inv, (C.jF v _).2.1, mul_inv_cancel], fun h => ?_⟩
  rw [← hF _ hy (h * (y * (finitePlaceEmbedding v (gv v y))⁻¹))]
  congr 1; group

structure PP [AdeleTopologyProperties k] (v : Pl k) (t : v.adicCompletion k) (ψ₁ : AdelicBoundedContinuous k n) (Good : Set (GL (Fin n) (v.adicCompletion k) × ℂ)) (w : G k n → ℂ) : Prop where
  lj : LocalZetaFunction.HasLevelAlong v (finitePlaceEmbedding v) t w
  og : ∀ x, gv v x = 1 → ∫ g, w (g * x) * (star ψ₁ : AdelicBoundedContinuous k n) g ∂ConverseTheoremPreliminaries.mu0 k n = 0
  id : ∀ p ∈ Good, ∀ z, gv v z = 1 → co 1 0 w (z * finitePlaceEmbedding v p.1) = p.2 * co 1 0 w z

variable [AdeleTopologyProperties k] {v : Pl k} {t : v.adicCompletion k} {ψ₁ : AdelicBoundedContinuous k n} {Good : Set (GL (Fin n) (v.adicCompletion k) × ℂ)}

theorem stable_rightTranslate_of_component_eq_one (C : AdelicGLComponentProperties k n) (A1 : CoefficientOperatorProperties k n 1) {w : G k n → ℂ} (h : PP v t ψ₁ Good w) (g : G k n) (hg : gv v g = 1) : PP v t ψ₁ Good (fun x => w (x * g)) := by
  refine ⟨fun κ hκ x => ?_, fun x hx => ?_, fun p hp z hz => ?_⟩
  · show w (x * finitePlaceEmbedding v κ * g) = w (x * g)
    rw [mul_assoc, localEmbedding_commute_of_component_eq_one₂ C v κ g hg, ← mul_assoc]; exact h.lj κ hκ _
  · have := h.og (x * g) (by rw [map_mul, hx, hg, one_mul])
    simpa only [mul_assoc] using this
  · rw [A1.rt, A1.rt, mul_assoc, localEmbedding_commute_of_component_eq_one₂ C v p.1 g hg, ← mul_assoc]
    exact h.id p hp (z * g) (by rw [map_mul, hz, hg, one_mul])

theorem PP_cv_haar_restrict (C : AdelicGLComponentProperties k n) (hp : St_psi) (ha : St_avg) (h1 : St_co1) [IsFiniteMeasure (ConverseTheoremPreliminaries.mu0 k n)] (φ : AdelicBoundedContinuous k n) (h : PP v t ψ₁ Good φ) (U : Set (G k n)) (mU : MeasurableSet U)
    (hU : ∀ y ∈ U, gv v y ∈ LocalZetaFunction.PrincipalCongruenceSubgroup₉ v n t) [Fact (Measure.haar U < ⊤)] : PP v t ψ₁ Good (cv (Measure.haar.restrict U) φ) := by
  have A1 := h1 k n 1
  refine ⟨fun κ hκ x => ?_, fun x hx => ?_, fun p hp' z hz => ?_⟩
  · show ∫ y, φ (x * finitePlaceEmbedding v κ * y) ∂(Measure.haar.restrict U) = ∫ y, φ (x * y) ∂(Measure.haar.restrict U)
    refine setIntegral_congr_fun mU fun y hy => ?_
    obtain ⟨y₀, h0, e⟩ := exists_component_eq_one_translate_eq C v t φ h.lj y (hU y hy)
    show φ (x * finitePlaceEmbedding v κ * y) = φ (x * y)
    rw [e, e, mul_assoc, localEmbedding_commute_of_component_eq_one₂ C v κ y₀ h0, ← mul_assoc]; exact h.lj κ hκ _
  · have sw := integral_integral_swap (μ := ConverseTheoremPreliminaries.mu0 k n) (ν := Measure.haar.restrict U) (f := fun g y => φ (g * x * y) * (star ψ₁ : AdelicBoundedContinuous k n) g)
      (Integrable.of_bound ((φ.continuous.comp ((continuous_fst.mul continuous_const).mul continuous_snd)).mul ((star ψ₁ : AdelicBoundedContinuous k n).continuous.comp continuous_fst)).aestronglyMeasurable
        (‖φ‖ * ‖(star ψ₁ : AdelicBoundedContinuous k n)‖) (.of_forall fun p => by
          rw [Function.uncurry, norm_mul]
          exact mul_le_mul (φ.norm_coe_le_norm _) ((star ψ₁ : AdelicBoundedContinuous k n).norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)))
    have e1 : ∀ g, (cv (Measure.haar.restrict U) φ) (g * x) * (star ψ₁ : AdelicBoundedContinuous k n) g = ∫ y, φ (g * x * y) * (star ψ₁ : AdelicBoundedContinuous k n) g ∂(Measure.haar.restrict U) := fun g => by
      rw [integral_mul_const]; rfl
    simp only [e1]
    rw [sw]
    have e2 : ∀ y ∈ U, ∫ g, φ (g * x * y) * (star ψ₁ : AdelicBoundedContinuous k n) g ∂ConverseTheoremPreliminaries.mu0 k n = 0 := fun y hy => by
      obtain ⟨y₀, h0, e⟩ := exists_component_eq_one_translate_eq C v t φ h.lj y (hU y hy)
      have := h.og (x * y₀) (by rw [map_mul, hx, h0, one_mul])
      simp only [e]
      simpa only [mul_assoc] using this
    rw [setIntegral_congr_fun mU (g := fun _ => (0 : ℂ)) e2, integral_zero]
  · have hW : LocalZetaFunction.HasLevelAlong v (finitePlaceEmbedding v) t (co 1 0 φ) := fun κ hκ g => by
      rw [← A1.rt]; congr 1; funext x; exact h.lj κ hκ x
    rw [cwL hp ha h1 k n 1 φ U 0 (Nat.zero_le _)]
    show ∫ y in U, co 1 0 φ (z * finitePlaceEmbedding v p.1 * y) ∂Measure.haar = p.2 * ∫ y in U, co 1 0 φ (z * y) ∂Measure.haar
    rw [← integral_const_mul]
    refine setIntegral_congr_fun mU fun y hy => ?_
    obtain ⟨y₀, h0, e⟩ := exists_component_eq_one_translate_eq C v t _ hW y (hU y hy)
    show co 1 0 φ (z * finitePlaceEmbedding v p.1 * y) = p.2 * co 1 0 φ (z * y)
    rw [e, e, mul_assoc, localEmbedding_commute_of_component_eq_one₂ C v p.1 y₀ h0, ← mul_assoc]
    exact h.id p hp' (z * y₀) (by rw [map_mul, hz, h0, one_mul])

end GeneralLinearForms.Proofs₂.MultiplicityOneSmoothVector
