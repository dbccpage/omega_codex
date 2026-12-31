import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.PoissonSummation.ZetaIntegralLinearity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InducedPairing.ConjugateLinearity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.AdelicComparison.EnumerationOfPlaces

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoissonSummationSchwartzBound
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.InnerProductFunctional (intg innerProduct_sub_left₂ conj_innerProduct)
open GeneralLinearForms.Proofs₂.InducedPairingConjugateLinearity (innerProduct_smul_add_right norm_innerProduct_le)

theorem scale₃ (σ : ℝ) (g : ℂ → ℂ) (C : ℝ) (hg : ∀ s : ℂ, s.re = σ → ‖g s‖ ≤ C) (x : ℕ → ℂ → ℂ) (y : ℂ → ℂ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ s : ℂ, s.re = σ → ‖x m s - y s‖ ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ s : ℂ, s.re = σ → ‖g s * x m s - g s * y s‖ ≤ ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / (|C| + 1)) (by positivity)
  refine ⟨N, fun m hm s hs => ?_⟩
  rw [← mul_sub, norm_mul]
  have h1 : ‖g s‖ * ‖x m s - y s‖ ≤ |C| * (ε / (|C| + 1)) := mul_le_mul ((hg s hs).trans (le_abs_self C)) (hN m hm s hs) (norm_nonneg _) (abs_nonneg _)
  have h2 : |C| * (ε / (|C| + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg C]
  linarith

theorem boundedOnStrips_sum {J : Type} (S : Finset J) (c : J → ℂ) (I : J → ℂ → ℂ) (h : ∀ j, IsEntireBoundedInStrips (I j)) : IsEntireBoundedInStrips fun s => ∑ j ∈ S, c j * I j s := by
  refine ⟨Differentiable.fun_sum fun j _ => (h j).1.const_mul _, fun a b => ?_⟩
  choose C hC using fun j => (h j).2 a b
  refine ⟨∑ j ∈ S, ‖c j‖ * C j, fun s h1 h2 => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC j s h1 h2) (norm_nonneg _)

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem ip_smul_add_left [IsFiniteMeasure (mu0 k n)] (w p p' : AdelicBoundedContinuous k n) (a : ℂ) :
    ip ((a • p + p' : AdelicBoundedContinuous k n) : G k n → ℂ) w = a * ip (p : G k n → ℂ) w + ip (p' : G k n → ℂ) w := by
  rw [← conj_innerProduct w, innerProduct_smul_add_right, map_add, map_mul, Complex.conj_conj, conj_innerProduct, conj_innerProduct]

def cc : Fin 4 → ℂ := ![1, I, -1, -I]

theorem pol [IsFiniteMeasure (mu0 k n)] (v v' : AdelicBoundedContinuous k n) (y : G k n) :
    ip (fun g => v (g * y)) v' = ∑ j : Fin 4, cc j / 4 * ip (fun g => (cc j • v' + v : AdelicBoundedContinuous k n) (g * y)) ((cc j • v' + v : AdelicBoundedContinuous k n) : G k n → ℂ) := by
  have e : ∀ c : ℂ, ip (fun g => (c • v' + v : AdelicBoundedContinuous k n) (g * y)) ((c • v' + v : AdelicBoundedContinuous k n) : G k n → ℂ) =
      conj c * (c * ip (RankinSelbergDefinitions.RightTranslationOperator₂ y v' : G k n → ℂ) v' + ip (RankinSelbergDefinitions.RightTranslationOperator₂ y v : G k n → ℂ) v') + (c * ip (RankinSelbergDefinitions.RightTranslationOperator₂ y v' : G k n → ℂ) v + ip (RankinSelbergDefinitions.RightTranslationOperator₂ y v : G k n → ℂ) v) := fun c => by
    have e1 : (fun g => (c • v' + v : AdelicBoundedContinuous k n) (g * y)) = ((c • RankinSelbergDefinitions.RightTranslationOperator₂ y v' + RankinSelbergDefinitions.RightTranslationOperator₂ y v : AdelicBoundedContinuous k n) : G k n → ℂ) := rfl
    rw [e1, innerProduct_smul_add_right, ip_smul_add_left, ip_smul_add_left]
  simp only [e, Fin.sum_univ_four, cc]
  have e2 : (fun g => v (g * y)) = (RankinSelbergDefinitions.RightTranslationOperator₂ y v : G k n → ℂ) := rfl
  rw [e2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_one, map_neg, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring_nf
  try simp only [Complex.I_sq]
  try ring

theorem continuous_innerProduct_left [IsFiniteMeasure (mu0 k n)] (ψ : AdelicBoundedContinuous k n) : Continuous fun a : AdelicBoundedContinuous k n => ip (a : G k n → ℂ) ψ := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (‖ψ‖ * (mu0 k n).real Set.univ)) fun a a' => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← innerProduct_sub_left₂, Real.coe_toNNReal _ (by positivity)]
  have := norm_innerProduct_le (a - a') ψ ‖a - a'‖ (fun g => (a - a').norm_coe_le_norm g)
  linarith

theorem pj_eq_jE_prod (A : UniformInfinitePlaces k 𝕜 ι) (x : ι → GL (Fin n) 𝕜) : pj A x = jE (((Finset.univ : Finset ι).toList.map fun i => A.infinitePlaceEmbedding₃ i (x i)).prod) := by
  unfold pj
  rw [map_list_prod, List.map_map]
  rfl

theorem continuous_matrixCoefficient_and_inv [IsFiniteMeasure (mu0 k n)] (A : UniformInfinitePlaces k 𝕜 ι) (φ ψ : AdelicBoundedContinuous k n) (hφ : Continuous fun x : GL (Fin n) (EE k) => RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) φ) :
    Continuous (fun x : ι → GL (Fin n) 𝕜 => ip (fun g => φ (g * pj A x)) ψ) ∧ Continuous (fun x : ι → GL (Fin n) 𝕜 => ip (fun g => φ (g * (pj A x)⁻¹)) ψ) := by
  have h1 : Continuous fun x : ι → GL (Fin n) 𝕜 => RankinSelbergDefinitions.RightTranslationOperator₂ (pj A x) φ := by
    simp only [pj_eq_jE_prod]
    exact hφ.comp (continuous_list_prod _ fun i _ => (GeneralLinearForms.Proofs₂.AdelicIteratedConvolution.placeInclusion_continuous A i).comp (continuous_apply i))
  refine ⟨(continuous_innerProduct_left ψ).comp h1, ?_⟩
  simp only [GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.prod_place_embedding_inv]
  exact ((continuous_innerProduct_left ψ).comp h1).comp continuous_inv

theorem norm_ip_translate_le [IsFiniteMeasure (mu0 k n)] (φ ψ : AdelicBoundedContinuous k n) (y : G k n) : ‖ip (fun g => φ (g * y)) ψ‖ ≤ ‖φ‖ * ‖ψ‖ * (mu0 k n).real Set.univ :=
  norm_innerProduct_le (RankinSelbergDefinitions.RightTranslationOperator₂ y φ) ψ ‖φ‖ fun g => φ.norm_coe_le_norm _

end GeneralLinearForms.Proofs₂.PoissonSummationSchwartzBound
