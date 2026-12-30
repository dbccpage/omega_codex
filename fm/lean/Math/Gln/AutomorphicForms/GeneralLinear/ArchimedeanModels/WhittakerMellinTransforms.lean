import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.SmoothRepresentationDefs

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

def Wcv {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (S : Finset (List (Fin n × Fin n × Bool))) (q : List (Fin n × Fin n × Bool) → ℂ) (v : X) : X :=
  ∑ w ∈ S, q w • vectorWordDerivative R w v
def Lc {𝕜 : Type} [RCLike 𝕜] {l : ℕ} (u : ℂ) (F : GL (Fin (1 + l)) 𝕜 → ℂ) (g : GL (Fin (1 + l)) 𝕜) : ℂ := ∑ σ : Equiv.Perm (Fin l), (σ.sign : ℤ) *
  (List.finRange l).foldr (fun a h y => elementaryLieDerivative (MonoidHom.id _) (lw a) (lw (σ a)) h y + if σ a = a then (u - (l : ℂ) / 2 + 1 + a.val) * h y else 0) F g

def FunctionalCoefficientsSmooth : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ), SmoothVectorSpace R 𝒱 𝔑 → Ctv 𝔑 𝒱 ℓ →
  (∀ v ∈ 𝒱, SmoothAt (MonoidHom.id _) (TwistedWhittakerCoefficient R ℓ z v) ∧ ∀ p g, fld p (TwistedWhittakerCoefficient R ℓ z v) g = TwistedWhittakerCoefficient R ℓ z (vectorDerivative R p v) g + (if p.1 = p.2.1 ∧ p.2.2 = false then z * dd 𝕜 else 0) * TwistedWhittakerCoefficient R ℓ z v g) ∧
  ∃ (r N : ℕ) (A : ℝ), ∀ v ∈ 𝒱, ∀ B, 𝔑 N v B → ∀ (g : GL (Fin n) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → ‖TwistedWhittakerCoefficient R ℓ z v g‖ ≤ A * B * C ^ r
def LowerBlockRestrictionSmooth : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop), SmoothVectorSpace R 𝒱 𝔑 →
  SmoothVectorSpace (R.comp blockOneEmbedding) 𝒱 𝔑 ∧ ∀ v ∈ 𝒱, ∀ p : Fin l × Fin l × Bool, vectorDerivative (R.comp blockOneEmbedding) p v = vectorDerivative R (lw p.1, lw p.2.1, p.2.2) v
def St_wt : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' kL kR, WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR →
  ∀ v ∈ 𝒱, IsWhittakerTypeWithGauges 1 (TwistedWhittakerCoefficient R ℓ z v)
def WhittakerMellinHolomorphic : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' kL kR, μ.IsAddHaarMeasure → 0 < l → WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR →
  ∃ σ₀ : ℝ, (∀ v ∈ 𝒱, ∀ i : ℤ, DifferentiableOn ℂ (fun s => DiagonalMellinTransform μ R ℓ z v (i, s)) {s | σ₀ < s.re} ∧ ∀ s : ℂ, σ₀ < s.re → IUc μ fun t => TwistedWhittakerCoefficient R ℓ z v (a1 t) * ch (i, s) t) ∧
    ∀ a b : ℝ, σ₀ < a → ∃ (N : ℕ) (C : ℝ), ∀ v ∈ 𝒱, ∀ B, 𝔑 N v B → ∀ (i : ℤ) (s : ℂ), a ≤ s.re → s.re ≤ b → ‖DiagonalMellinTransform μ R ℓ z v (i, s)‖ ≤ C * B
def CapelliFirstRowExpansion : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (l : ℕ), ∃ (S : Finset (List (Fin (1 + l) × Fin (1 + l) × Bool))) (q : ℕ → Fin l → List (Fin (1 + l) × Fin (1 + l) × Bool) → ℂ) (q₀ : ℕ → List (Fin (1 + l) × Fin (1 + l) × Bool) → ℂ),
  ∀ F : GL (Fin (1 + l)) 𝕜 → ℂ, SmoothAt (MonoidHom.id _) F → ∀ u g, (Lc u F g = ∑ j ∈ Finset.range (l + 1), u ^ j * ∑ w ∈ S, q₀ j w * wordDerivative w F g) ∧
    capelli (MonoidHom.id _) u F g = elementaryLieDerivative (MonoidHom.id _) i0 i0 (Lc u F) g + (u - (l : ℂ) / 2) * Lc u F g +
      ∑ b : Fin l, ∑ j ∈ Finset.range (l + 1), u ^ j * elementaryLieDerivative (MonoidHom.id _) i0 (lw b) (fun y => ∑ w ∈ S, q j b w * wordDerivative w F y) g
def MellinIntegrationByParts : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (φ : GL (Fin 1) 𝕜 → ℂ) (ξ : CharacterEntry), μ.IsAddHaarMeasure → SmoothAt (MonoidHom.id _) φ →
  IUc μ (fun t => φ (dg fun _ => t) * ch ξ t) → IUc μ (fun t => elementaryLieDerivative (MonoidHom.id _) 0 0 φ (dg fun _ => t) * ch ξ t) →
  (∀ b : Bool, IUc μ fun t => fld (0, 0, b) φ (dg fun _ => t) * ch ξ t) → UnitsIntegral μ (fun t => elementaryLieDerivative (MonoidHom.id _) 0 0 φ (dg fun _ => t) * ch ξ t) = -rA 𝕜 ξ * UnitsIntegral μ fun t => φ (dg fun _ => t) * ch ξ t
def WhittakerMellinRecursions : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ) (z : ℂ), μ.IsAddHaarMeasure → 0 < l → ∃ (S : Finset (List (Fin (1 + l) × Fin (1 + l) × Bool))) (q q' : ℕ → List (Fin (1 + l) × Fin (1 + l) × Bool) → ℂ),
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) p p' kL kR, WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR → ∃ σ₀ : ℝ, ∀ v ∈ 𝒱, ∀ ξ : CharacterEntry, σ₀ < ξ.2.re →
    (p.map (rA 𝕜 ξ + (l : ℂ) / 2 + ·)).prod * DiagonalMellinTransform μ R ℓ z v ξ = ∑ j ∈ Finset.range (l + 1), (rA 𝕜 ξ + (l : ℂ) / 2) ^ j * DiagonalMellinTransform μ R ℓ z (Wcv R S (q j) v) (ξ + e1 𝕜) ∧
    (p'.map (rB 𝕜 ξ + (l : ℂ) / 2 + ·)).prod * DiagonalMellinTransform μ R ℓ z v ξ = ∑ j ∈ Finset.range (l + 1), (rB 𝕜 ξ + (l : ℂ) / 2) ^ j * DiagonalMellinTransform μ R ℓ z (Wcv R S (q' j) v) (ξ + e1b 𝕜)
def WhittakerMellinEntireContinuation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' kL kR, μ.IsAddHaarMeasure → 0 < l → WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR → ∃ σ₀ H, IsEntireMellinContinuation μ R 𝒱 𝔑 ℓ z p p' σ₀ H

end GeneralLinearForms.ArchimedeanModels
