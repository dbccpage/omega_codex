import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.KernelAdjoints
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.InducedModels
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.CoefficientFubini

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionSmoothVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (groupIntegrable_mono extendByZero_of_isUnit extendByZero_eq_zero_of_not_isUnit₂)
open GeneralLinearForms.Proofs₂.AdmissibilityInducedModels (IG_add_of_igc groupIntegral_const_mul)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (A : UniformInfinitePlaces k 𝕜 ι)

theorem integrable_kernel_mul_translate₃ {F : GL (Fin n) 𝕜 → ℂ} (hF : IsRapidlyIntegrableKernel μ F) (i : ι) (v : AdelicBoundedContinuous k n) (g : G k n) : IGc μ (fun x => F x * v (g * jA A i x)) := by
  refine groupIntegrable_mono μ ‖v‖ ?_ (fun y => ?_) (hF.2 0)
  · exact (hF.1.mul (v.continuous.comp (continuous_const.mul (GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding A i)))).measurable
  · rw [norm_mul, mul_comm]
    simpa using mul_le_mul_of_nonneg_right (v.norm_coe_le_norm (g * jA A i y)) (norm_nonneg (F y))

def KernelIntegralNorm (F : GL (Fin n) 𝕜 → ℂ) : ℝ := ∫ x : Mx n 𝕜, ‖ex0 F x / md (of x).det ^ n‖ ∂muM μ n n

theorem bd {F : GL (Fin n) 𝕜 → ℂ} (hF : IsRapidlyIntegrableKernel μ F) (i : ι) (v : G k n → ℂ) (B : ℝ) (hv : ∀ g, ‖v g‖ ≤ B) (g : G k n) : ‖cJ μ A i F v g‖ ≤ KernelIntegralNorm μ F * B := by
  have h0 : IGc μ F := by simpa using hF.2 0
  unfold IGc at h0
  unfold cJ GeneralLinearIntegral KernelIntegralNorm
  rw [mul_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (h0.norm.const_mul B) (Eventually.of_forall fun x => ?_)
  by_cases hx : IsUnit (of x)
  · rw [extendByZero_of_isUnit _ hx, extendByZero_of_isUnit _ hx, norm_div, norm_div, norm_mul, ← mul_div_assoc, mul_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hv _) (norm_nonneg _)) (norm_nonneg _)
  · rw [extendByZero_eq_zero_of_not_isUnit₂ _ hx, extendByZero_eq_zero_of_not_isUnit₂ _ hx]; simp

def ta {F : GL (Fin n) 𝕜 → ℂ} (hF : IsRapidlyIntegrableKernel μ F) (i : ι) (g : G k n) : AdelicBoundedContinuous k n →ₗ[ℂ] ℂ where
  toFun v := cJ μ A i F v g
  map_add' v w := by
    unfold cJ
    rw [← IG_add_of_igc μ (integrable_kernel_mul_translate₃ μ A hF i v g) (integrable_kernel_mul_translate₃ μ A hF i w g)]
    congr 1; funext x
    simp [mul_add]
  map_smul' c v := by
    unfold cJ
    rw [RingHom.id_apply, smul_eq_mul, ← groupIntegral_const_mul]
    congr 1; funext x
    simp; ring

theorem convolutionFunctional_apply {F : GL (Fin n) 𝕜 → ℂ} (hF : IsRapidlyIntegrableKernel μ F) (i : ι) (g : G k n) (v : AdelicBoundedContinuous k n) : ta μ A hF i g v = cJ μ A i F v g := rfl

theorem convolutionFunctional_continuous {F : GL (Fin n) 𝕜 → ℂ} (hF : IsRapidlyIntegrableKernel μ F) (i : ι) (g : G k n) (𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)) : Ctv (DerivativeWordsBound A) 𝒱 (ta μ A hF i g) := by
  refine ⟨0, KernelIntegralNorm μ F, fun v _ B hB => ?_⟩
  exact bd μ A hF i v B (fun g => hB [] (le_refl _) g) g

def fo {V : Type} [AddCommGroup V] [Module ℂ V] (Q : ι → V →ₗ[ℂ] V) (l : List ι) : V →ₗ[ℂ] V := l.foldr (fun i T => Q i ∘ₗ T) LinearMap.id

theorem fo_apply_comm_of_comm {V : Type} [AddCommGroup V] [Module ℂ V] (Q : ι → V →ₗ[ℂ] V) (i : ι) : ∀ (l : List ι), (∀ j ∈ l, ∀ b, Q i (Q j b) = Q j (Q i b)) →
    ∀ b, fo Q l (Q i b) = Q i (fo Q l b) := by
  intro l
  induction l with
  | nil => intro _ b; rfl
  | cons j l ih =>
    intro h b
    show Q j (fo Q l (Q i b)) = Q i (Q j (fo Q l b))
    rw [ih (fun j' hj' => h j' (List.mem_cons_of_mem _ hj')), h j (List.mem_cons_self)]

theorem foldComp_adjoint_of_commute {V : Type} [AddCommGroup V] [Module ℂ V] (P Q : ι → V →ₗ[ℂ] V) (B : V → V → ℂ) (hB : ∀ i a b, B (P i a) b = B a (Q i b))
    (hQ : ∀ i j, i ≠ j → ∀ b, Q i (Q j b) = Q j (Q i b)) : ∀ (l : List ι), l.Nodup → ∀ a b, B (fo P l a) b = B a (fo Q l b) := by
  intro l
  induction l with
  | nil => intro _ a b; rfl
  | cons i l ih =>
    intro h a b
    rw [List.nodup_cons] at h
    show B (P i (fo P l a)) b = B a (Q i (fo Q l b))
    rw [hB, ih h.2, fo_apply_comm_of_comm Q i l (fun j hj => hQ i j (fun e => h.1 (e ▸ hj)))]

end GeneralLinearForms.Proofs₂.ConvolutionSmoothVectors
