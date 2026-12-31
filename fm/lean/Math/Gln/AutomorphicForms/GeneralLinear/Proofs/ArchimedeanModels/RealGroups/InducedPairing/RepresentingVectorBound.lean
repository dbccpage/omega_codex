import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InducedPairing.FactorisationExpansion

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedPairingRepresentingVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)
  {ι : Type} [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) {n : ℕ} (𝒰 𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)) [AdeleTopologyProperties k] [IsFiniteMeasure (mu0 k n)]

omit [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype ι] in
lemma sq_integral_norm_le_measure_mul_normSq (u : AdelicBoundedContinuous k n) : (∫ y, ‖u y‖ ∂mu0 k n) ^ 2 ≤ (mu0 k n).real Set.univ * n2 (u : G k n → ℂ) := by
  refine cs (mu0 k n) (fun y => ‖u y‖) (BoundedContinuousFunction.integrable _ u).norm ?_
  refine (integrable_const (‖u‖ ^ 2)).mono' (u.continuous.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (u.norm_coe_le_norm y) 2

def co𝒱 : 𝒱 →ₗ[ℂ] (G k n → ℂ) where
  toFun v := (v.1 : G k n → ℂ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem one (l : 𝒱 →ₗ[ℂ] ℂ) (T1 T2 T3 : 𝒱 →ₗ[ℂ] 𝒱) (F1 : ι → GL (Fin n) 𝕜 → ℂ)
    (hT1 : ∀ b : 𝒱, ((T1 b).1 : G k n → ℂ) = complexKernelOperatorProd μ A F1 b.1)
    (Cg : ℝ) (hg : ∀ (u : 𝒱) g, ‖(T2 u).1 g‖ ≤ Cg * ∫ y, ‖u.1 y‖ ∂mu0 k n)
    (Cn Cp Bp : ℝ) (N1 : ℕ) (hn : ∀ u : 𝒱, DerivativeWordsBound A N1 (T3 u).1 (Cn * ‖u.1‖))
    (hp : ∀ (u : 𝒱) B, DerivativeWordsBound A N1 u.1 B → ‖l u‖ ≤ Cp * B * Bp) (hBp : 0 ≤ Bp) (C1 : ℝ)
    (hrz : ∀ (Λ : (G k n → ℂ) →ₗ[ℂ] ℂ) (C : ℝ), 0 ≤ C → (∀ b ∈ 𝒱, ‖Λ b‖ ^ 2 ≤ C * n2 (b : G k n → ℂ)) →
      ∃ p ∈ 𝒰, (∀ b ∈ 𝒱, Λ (complexKernelOperatorProd μ A F1 b) = ip (b : G k n → ℂ) p) ∧ ‖p‖ ≤ C1 * √C) :
    ∃ p ∈ 𝒰, (∀ v : 𝒱, l (T3 (T2 (T1 v))) = ip (v.1 : G k n → ℂ) p) ∧
      ‖p‖ ≤ |C1| * (|Cp| * |Cn| * |Cg| * √((mu0 k n).real Set.univ)) * Bp := by
  set V := (mu0 k n).real Set.univ with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hc : Function.Injective (co𝒱 𝒱) := fun a b h => Subtype.ext (DFunLike.coe_injective h)
  obtain ⟨Λ, hΛ⟩ := ext_fun (co𝒱 𝒱) hc (l ∘ₗ T3 ∘ₗ T2)
  set K := |Cp| * |Cn| * |Cg| * Bp with hK
  have hK0 : 0 ≤ K := by positivity
  have b1 : ∀ u : 𝒱, ‖l (T3 (T2 u))‖ ≤ K * ∫ y, ‖u.1 y‖ ∂mu0 k n := fun u => by
    have hI : 0 ≤ ∫ y, ‖u.1 y‖ ∂mu0 k n := integral_nonneg fun y => norm_nonneg _
    have h2 : ‖(T2 u).1‖ ≤ |Cg| * ∫ y, ‖u.1 y‖ ∂mu0 k n :=
      (BoundedContinuousFunction.norm_le (by positivity)).2 fun g =>
        (hg u g).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hI)
    have h3 := hp _ _ (hn (T2 u))
    have h4 : Cp * Cn ≤ |Cp| * |Cn| := by rw [← abs_mul]; exact le_abs_self _
    calc ‖l (T3 (T2 u))‖ ≤ Cp * (Cn * ‖(T2 u).1‖) * Bp := h3
      _ = (Cp * Cn) * (‖(T2 u).1‖ * Bp) := by ring
      _ ≤ (|Cp| * |Cn|) * (‖(T2 u).1‖ * Bp) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ ≤ (|Cp| * |Cn|) * ((|Cg| * ∫ y, ‖u.1 y‖ ∂mu0 k n) * Bp) := by gcongr
      _ = _ := by rw [hK]; ring
  obtain ⟨p, p1, p2, p3⟩ := hrz Λ (K ^ 2 * V) (by positivity) (fun b hb => by
    have e : Λ b = l (T3 (T2 ⟨b, hb⟩)) := hΛ ⟨b, hb⟩
    rw [e]
    have hI : 0 ≤ ∫ y, ‖b y‖ ∂mu0 k n := integral_nonneg fun y => norm_nonneg _
    calc ‖l (T3 (T2 ⟨b, hb⟩))‖ ^ 2 ≤ (K * ∫ y, ‖b y‖ ∂mu0 k n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (b1 ⟨b, hb⟩) 2
      _ = K ^ 2 * (∫ y, ‖b y‖ ∂mu0 k n) ^ 2 := by ring
      _ ≤ K ^ 2 * (V * n2 (b : G k n → ℂ)) := by gcongr; exact sq_integral_norm_le_measure_mul_normSq b
      _ = _ := by ring)
  refine ⟨p, p1, fun v => ?_, ?_⟩
  · rw [← p2 v.1 v.2, ← hT1 v]
    exact (hΛ (T1 v)).symm
  · have hs : √(K ^ 2 * V) = K * √V := by rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK0]
    rw [hs] at p3
    calc ‖p‖ ≤ C1 * (K * √V) := p3
      _ ≤ |C1| * (K * √V) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = _ := by rw [hK]; ring

end GeneralLinearForms.Proofs₂.InducedPairingRepresentingVector
