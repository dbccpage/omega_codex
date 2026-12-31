import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InducedPairing.UnitarySupNorm
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.PrincipalSeriesMap

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedPairingRepresentingVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)
  {ι : Type} [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) {n : ℕ} (𝒰 𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)) (τ : AdelicBoundedContinuous k n →ₗ[ℂ] ℂ) (ν : Measure (GL (Fin n) 𝕜))

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem PKl (φ : ι → GL (Fin n) 𝕜 → ℂ)
    (hI : ∀ v ∈ 𝒱, Integrable (fun o : ι → GL (Fin n) 𝕜 => τ (RankinSelbergDefinitions.RightTranslationOperator₂ (pj A o) v) * ∏ i, conj (φ i (o i))) (Measure.pi fun _ => ν)) :
    ∃ l : 𝒱 →ₗ[ℂ] ℂ, ∀ v : 𝒱, l v = TranslateFunctionalIntegral ν A τ φ v.1 :=
  ⟨{ toFun := fun v => TranslateFunctionalIntegral ν A τ φ v.1
     map_add' := fun v v' => by
       unfold TranslateFunctionalIntegral
       rw [← integral_add (hI _ v.2) (hI _ v'.2)]
       congr 1; funext o
       rw [Submodule.coe_add, map_add, map_add, add_mul]
     map_smul' := fun c v => by
       unfold TranslateFunctionalIntegral
       rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
       congr 1; funext o
       rw [Submodule.coe_smul, map_smul, map_smul, smul_eq_mul, mul_assoc] }, fun _ => rfl⟩

theorem step (S : Finset (List (Fin n × Fin n × Bool))) (b : List (Fin n × Fin n × Bool) → GL (Fin n) 𝕜 → ℂ) (φ : ι → GL (Fin n) 𝕜 → ℂ)
    (hdm : ∀ i g, φ i g = ∑ w ∈ S, GeneralLinearIntegral μ fun x => b w x * wordDerivative w (φ i) (g * x)) (v : AdelicBoundedContinuous k n)
    (hint : ∀ w ∈ Fintype.piFinset fun _ : ι => S, Integrable (fun o : ι → GL (Fin n) 𝕜 => τ (RankinSelbergDefinitions.RightTranslationOperator₂ (pj A o) v) *
      ∏ i, conj (GeneralLinearIntegral μ fun x => b (w i) x * wordDerivative (w i) (φ i) (o i * x))) (Measure.pi fun _ => ν)) :
    TranslateFunctionalIntegral ν A τ φ v = ∑ w ∈ Fintype.piFinset fun _ : ι => S, TranslateFunctionalIntegral ν A τ (fun i g => GeneralLinearIntegral μ fun x => b (w i) x * wordDerivative (w i) (φ i) (g * x)) v := by
  unfold TranslateFunctionalIntegral
  rw [← integral_finset_sum _ hint]
  congr 1; funext o
  rw [← Finset.mul_sum]
  congr 1
  simp only [hdm, map_sum]
  exact Finset.prod_univ_sum (fun _ => S) fun i w => conj (GeneralLinearIntegral μ fun x => b w x * wordDerivative w (φ i) (o i * x))

variable [AdeleTopologyProperties k] [IsFiniteMeasure (mu0 k n)]

omit [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype ι] in
theorem innerProduct_sum_right {Idx : Type} (J : Finset Idx) (u : AdelicBoundedContinuous k n) (p : Idx → AdelicBoundedContinuous k n) :
    ip (u : G k n → ℂ) ((∑ t ∈ J, p t : AdelicBoundedContinuous k n) : G k n → ℂ) = ∑ t ∈ J, ip (u : G k n → ℂ) (p t) := by
  unfold ip
  have hi : ∀ t, Integrable (fun g => u g * conj (p t g)) (mu0 k n) := fun t => by
    have : Integrable (u * star (p t) : AdelicBoundedContinuous k n) (mu0 k n) := BoundedContinuousFunction.integrable _ _
    exact this
  rw [← integral_finset_sum _ fun t _ => hi t]
  congr 1; funext g
  rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply, map_sum, Finset.mul_sum]

omit [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype ι] in
theorem assemble {Idx : Type} (J : Finset Idx) (P : 𝒱 → ℂ) (q : Idx → 𝒱 → ℂ) (hsum : ∀ v, P v = ∑ t ∈ J, q t v) (c : Idx → ℝ)
    (hp : ∀ t ∈ J, ∃ p ∈ 𝒰, (∀ v : 𝒱, q t v = ip (v.1 : G k n → ℂ) p) ∧ ‖p‖ ≤ c t) :
    ∃ p ∈ 𝒰, (∀ v : 𝒱, P v = ip (v.1 : G k n → ℂ) p) ∧ ‖p‖ ≤ ∑ t ∈ J, c t := by
  have hp' : ∀ t, ∃ p : AdelicBoundedContinuous k n, t ∈ J → p ∈ 𝒰 ∧ (∀ v : 𝒱, q t v = ip (v.1 : G k n → ℂ) p) ∧ ‖p‖ ≤ c t := fun t => by
    by_cases h : t ∈ J
    · obtain ⟨p, h1, h2⟩ := hp t h; exact ⟨p, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose p hp2 using hp'
  refine ⟨∑ t ∈ J, p t, 𝒰.sum_mem fun t ht => (hp2 t ht).1, fun v => ?_, ?_⟩
  · rw [hsum, innerProduct_sum_right]
    exact Finset.sum_congr rfl fun t ht => (hp2 t ht).2.1 v
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => (hp2 t ht).2.2)

end GeneralLinearForms.Proofs₂.InducedPairingRepresentingVector
