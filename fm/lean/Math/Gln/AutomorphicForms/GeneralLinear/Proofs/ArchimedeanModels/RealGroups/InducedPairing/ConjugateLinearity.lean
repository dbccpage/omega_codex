import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.PrincipalSeriesMap
import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.IwasawaFlatSections
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.AutomorphicForms.OrthogonalComplement.InnerProductFunctional

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedPairingConjugateLinearity
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.InnerProductFunctional (intg innerProduct_sub_left₂ conj_innerProduct)

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem innerProduct_smul_add_right [IsFiniteMeasure (mu0 k n)] (v p p' : AdelicBoundedContinuous k n) (a : ℂ) :
    ip (v : G k n → ℂ) ((a • p + p' : AdelicBoundedContinuous k n) : G k n → ℂ) = conj a * ip (v : G k n → ℂ) p + ip (v : G k n → ℂ) p' := by
  unfold ip
  rw [← integral_const_mul, ← integral_add ((intg v p).const_mul _) (intg v p')]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_smul, Pi.add_apply, smul_eq_mul, map_add, map_mul]
  ring

theorem norm_innerProduct_le [IsFiniteMeasure (mu0 k n)] (a b : AdelicBoundedContinuous k n) (ε : ℝ) (h : ∀ g, ‖a g‖ ≤ ε) :
    ‖ip (a : G k n → ℂ) b‖ ≤ ε * ‖b‖ * (mu0 k n).real Set.univ := by
  unfold ip
  refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun g => ?_)
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul (h g) (b.norm_coe_le_norm g) (norm_nonneg _) ((norm_nonneg _).trans (h g))

theorem small {a K : ℝ} (hK : 0 ≤ K) (h : ∀ ε : ℝ, 0 < ε → a ≤ ε * K) : a ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := h (ε / (K + 1)) (by positivity)
  have h2 : ε / (K + 1) * K ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

theorem uq0 [IsFiniteMeasure (mu0 k n)] (𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)) (q : AdelicBoundedContinuous k n) (hn : ip (q : G k n → ℂ) q = 0 → q = 0)
    (hd : ∀ ε : ℝ, 0 < ε → ∃ v ∈ 𝒱, ∀ g, ‖v g - q g‖ ≤ ε) (h : ∀ v ∈ 𝒱, ip (v : G k n → ℂ) q = 0) : q = 0 := by
  refine hn (norm_le_zero_iff.1 (small (K := ‖q‖ * (mu0 k n).real Set.univ) (by positivity) fun ε hε => ?_))
  obtain ⟨v, hv, hb⟩ := hd ε hε
  have h1 := innerProduct_sub_left₂ q v q
  rw [h v hv, sub_zero] at h1
  rw [← h1, ← mul_assoc]
  refine norm_innerProduct_le _ _ _ fun g => ?_
  rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, norm_sub_rev]
  exact hb g

theorem prod_conj_update (φ : ι → GL (Fin n) 𝕜 → ℂ) (i : ι) (w : GL (Fin n) 𝕜 → ℂ) (o : ι → GL (Fin n) 𝕜) :
    ∏ j, conj (Function.update φ i w j (o j)) = conj (w (o i)) * ∏ j ∈ Finset.univ.erase i, conj (φ j (o j)) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem inducedPairing_update_smul_add (ν : Measure (GL (Fin n) 𝕜)) (A : UniformInfinitePlaces k 𝕜 ι) (τ : AdelicBoundedContinuous k n →ₗ[ℂ] ℂ) (v : AdelicBoundedContinuous k n)
    (hI : ∀ h : ι → GL (Fin n) 𝕜 → ℂ, (∀ i, Continuous (h i)) → Integrable (fun o : ι → GL (Fin n) 𝕜 => τ (RankinSelbergDefinitions.RightTranslationOperator₂ (pj A o) v) * ∏ i, conj (h i (o i))) (Measure.pi fun _ => ν))
    (φ : ι → GL (Fin n) 𝕜 → ℂ) (hφ : ∀ i, Continuous (φ i)) (i : ι) (φ' : GL (Fin n) 𝕜 → ℂ) (hφ' : Continuous φ') (a : ℂ) :
    TranslateFunctionalIntegral ν A τ (Function.update φ i (a • φ i + φ')) v = conj a * TranslateFunctionalIntegral ν A τ φ v + TranslateFunctionalIntegral ν A τ (Function.update φ i φ') v := by
  have hc : ∀ j, Continuous (Function.update φ i φ' j) := fun j => by
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact hφ'
    · rw [Function.update_of_ne hj]; exact hφ j
  unfold TranslateFunctionalIntegral
  rw [← integral_const_mul, ← integral_add ((hI φ hφ).const_mul _) (hI _ hc)]
  refine integral_congr_ae (Eventually.of_forall fun o => ?_)
  simp only [prod_conj_update]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => conj (φ j (o j))) (Finset.mem_univ i)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
  ring

end GeneralLinearForms.Proofs₂.InducedPairingConjugateLinearity
