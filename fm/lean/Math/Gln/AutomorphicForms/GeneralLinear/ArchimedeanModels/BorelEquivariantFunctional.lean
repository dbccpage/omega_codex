import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.WhittakerMellinTransforms

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

structure IsLeadingCoefficientAtPole {𝕜 : Type} [RCLike 𝕜] {l : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (𝒱 : Submodule ℂ X) (p p' : Multiset ℂ) (H : ℤ → 𝒱 →ₗ[ℂ] (ℂ → ℂ)) (i₀ : ℤ) (s₀ : ℂ) (ℓ' : X →ₗ[ℂ] ℂ) : Prop where
  top : ∃ ν ℓ₀, Top (H i₀) s₀ ν ℓ₀ ∧ ∀ v : 𝒱, ℓ' v.val = ℓ₀ v
  tp : TPo (H i₀) (fun s => ReciprocalGammaProduct 𝕜 l p p' (i₀, s)) s₀
  n1 : ¬ TPo (H (i₀ + 1)) (fun s => ReciprocalGammaProduct 𝕜 l p p' (i₀ + 1, s)) (s₀ + 1 / (dd 𝕜 : ℂ))
  n2 : ¬ TPo (H (i₀ - 1)) (fun s => ReciprocalGammaProduct 𝕜 l p p' (i₀ - 1, s)) (s₀ + 1 / (dd 𝕜 : ℂ))

def St_quo : Prop := ∀ F G : ℂ → ℂ, Differentiable ℂ F → Differentiable ℂ G → (∃ s, G s ≠ 0) → (∀ s₀ m, Van G s₀ (m + 1) → iteratedDeriv m F s₀ = 0) → ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ s, F s = G s * E s
def St_pole : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' kL kR σ₀ H, IsSelfDualMeasure μ → 0 < l → WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR → IsEntireMellinContinuation μ R 𝒱 𝔑 ℓ z p p' σ₀ H →
  ∃ s₁, TPo (H 0) (fun s => ReciprocalGammaProduct 𝕜 l p p' (0, s)) s₁
def LeadingFunctionalOfPole : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' σ₀ H s₁, IsEntireMellinContinuation μ R 𝒱 𝔑 ℓ z p p' σ₀ H → TPo (H 0) (fun s => ReciprocalGammaProduct 𝕜 l p p' (0, s)) s₁ →
  ∃ i₀ s₀ ℓ', IsLeadingCoefficientAtPole (𝕜 := 𝕜) (l := l) 𝒱 p p' H i₀ s₀ ℓ'
def LeadingFunctionalVanishing : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' σ₀ H i₀ s₀ ℓ', IsEntireMellinContinuation μ R 𝒱 𝔑 ℓ z p p' σ₀ H → IsLeadingCoefficientAtPole (𝕜 := 𝕜) (l := l) 𝒱 p p' H i₀ s₀ ℓ' →
  ∀ v ∈ 𝒱, (∀ t : 𝕜ˣ, ℓ (R (a1 t) v) = 0) → ℓ' v = 0
def LeadingFunctionalTorusEquivariance : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' kL kR σ₀ H i₀ s₀ ℓ', μ.IsAddHaarMeasure → WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR → IsEntireMellinContinuation μ R 𝒱 𝔑 ℓ z p p' σ₀ H → IsLeadingCoefficientAtPole (𝕜 := 𝕜) (l := l) 𝒱 p p' H i₀ s₀ ℓ' →
  (∃ v ∈ 𝒱, ℓ' v ≠ 0) ∧ Ctv 𝔑 𝒱 ℓ' ∧ (∀ v ∈ 𝒱, ∀ t : GL (Fin 1) 𝕜, TwistedWhittakerCoefficient R ℓ' z v (bl t 1) = ch (-(i₀, s₀) - (0, (l : ℂ) / 2)) (dt t) * mp t.val.det ((l : ℂ) / 2) * ℓ' v) ∧
  ∀ v ∈ 𝒱, ∀ y : GL (Fin l) 𝕜, Uni y → ℓ' (R (bl 1 y) v) = ek (sup 0 y) * ℓ' v
def LeadingFunctionalUnipotentInvariance : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' kL kR σ₀ H i₀ s₀ ℓ', μ.IsAddHaarMeasure → 0 < l → WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR → IsEntireMellinContinuation μ R 𝒱 𝔑 ℓ z p p' σ₀ H → IsLeadingCoefficientAtPole (𝕜 := 𝕜) (l := l) 𝒱 p p' H i₀ s₀ ℓ' → Ctv 𝔑 𝒱 ℓ' →
  ∀ v ∈ 𝒱, ∀ u : Fin 1 → Fin l → 𝕜, ℓ' (R (hi u) v) = ℓ' v
def LeadingFunctionalFunctionalEquation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' kL kR σ₀ H i₀ s₀ ℓ', IsSelfDualMeasure μ → 0 < l → WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR → IsEntireMellinContinuation μ R 𝒱 𝔑 ℓ z p p' σ₀ H → IsLeadingCoefficientAtPole (𝕜 := 𝕜) (l := l) 𝒱 p p' H i₀ s₀ ℓ' →
  ∀ v ∈ 𝒱, FEk μ (MonoidHom.id _) kL kR (TwistedWhittakerCoefficient R ℓ' z v)
def BorelEquivariantFunctionalRankOne : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + 0)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' kL kR, IsSelfDualMeasure μ → WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR →
  ∃ x ℓ', IsParabolicEquivariantFunctional R 𝒱 𝔑 z x ℓ' ∧ (∀ v ∈ 𝒱, FEk μ (MonoidHom.id _) kL kR (TwistedWhittakerCoefficient R ℓ' z v)) ∧ ∀ v ∈ 𝒱, (∀ g, ℓ (R g v) = 0) → ℓ' v = 0
def St_peel : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' kL kR, IsSelfDualMeasure μ → WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR →
  ∃ x ℓ', IsParabolicEquivariantFunctional R 𝒱 𝔑 z x ℓ' ∧ (∀ v ∈ 𝒱, FEk μ (MonoidHom.id _) kL kR (TwistedWhittakerCoefficient R ℓ' z v)) ∧ ∀ v ∈ 𝒱, (∀ g, ℓ (R g v) = 0) → ℓ' v = 0
def DominatedFunctionalCoefficients : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' kL kR ℓ', WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR → Ctv 𝔑 𝒱 ℓ' → (∀ v ∈ 𝒱, (∀ g, ℓ (R g v) = 0) → ℓ' v = 0) →
  ∀ v ∈ 𝒱, InfAt (MonoidHom.id _) (TwistedWhittakerCoefficient R ℓ' z v) p ∧ HasConjugateInfinitesimalCharacter (MonoidHom.id _) (TwistedWhittakerCoefficient R ℓ' z v) p'
def St_low : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (z : ℂ) (p p' : Multiset ℂ) x ℓ', SmoothVectorSpace R 𝒱 𝔑 → IsParabolicEquivariantFunctional R 𝒱 𝔑 z x ℓ' →
  (∀ v ∈ 𝒱, InfAt (MonoidHom.id _) (TwistedWhittakerCoefficient R ℓ' z v) p ∧ HasConjugateInfinitesimalCharacter (MonoidHom.id _) (TwistedWhittakerCoefficient R ℓ' z v) p') →
  ∃ p₁ p₁', p = rA 𝕜 x ::ₘ p₁ ∧ p' = rB 𝕜 x ::ₘ p₁' ∧ ∀ v ∈ 𝒱, InfAt (MonoidHom.id _) (TwistedWhittakerCoefficient (R.comp blockOneEmbedding) ℓ' (z + 1 / 2) v) p₁ ∧ HasConjugateInfinitesimalCharacter (MonoidHom.id _) (TwistedWhittakerCoefficient (R.comp blockOneEmbedding) ℓ' (z + 1 / 2) v) p₁'
def St_next : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' kL kR x ℓ', IsSelfDualMeasure μ → WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR → IsParabolicEquivariantFunctional R 𝒱 𝔑 z x ℓ' → (∀ v ∈ 𝒱, FEk μ (MonoidHom.id _) kL kR (TwistedWhittakerCoefficient R ℓ' z v)) →
  (∀ v ∈ 𝒱, (∀ g, ℓ (R g v) = 0) → ℓ' v = 0) → ∃ p₁ p₁', p = rA 𝕜 x ::ₘ p₁ ∧ p' = rB 𝕜 x ::ₘ p₁' ∧
    WhittakerFunctionalSetting μ (R.comp blockOneEmbedding) 𝒱 𝔑 ℓ' (z + 1 / 2) p₁ p₁' (cvU μ kL fun t => rightFactorKernel x.1 t / ch x t) (cvU μ kR fun t => leftFactorKernel x.1 t / ch x t)
def St_asm : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (z : ℂ) x ℓ' L τ, SmoothVectorSpace R 𝒱 𝔑 → IsParabolicEquivariantFunctional R 𝒱 𝔑 z x ℓ' →
  Emb (R.comp blockOneEmbedding) 𝒱 𝔑 (z + 1 / 2) L τ → (∀ v ∈ 𝒱, (∀ h, ℓ' (R (bl 1 h) v) = 0) → τ v = 0) → Emb R 𝒱 𝔑 z (x :: L) τ
def St_loc : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' kL kR, IsSelfDualMeasure μ → WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR →
  ∃ L τ, Emb R 𝒱 𝔑 z L τ ∧ (L : Multiset CharacterEntry).map (rA 𝕜) = p ∧ (L : Multiset CharacterEntry).map (rB 𝕜) = p' ∧ ∀ v ∈ 𝒱, (∀ g, ℓ (R g v) = 0) → τ v = 0

end GeneralLinearForms.ArchimedeanModels
