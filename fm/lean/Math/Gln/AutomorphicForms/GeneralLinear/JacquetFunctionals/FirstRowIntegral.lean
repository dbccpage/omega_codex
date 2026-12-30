import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.ExponentLoweringOperator

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def IsWhittakerFunctionalOn (c : 𝕜) (V : Set (GL (Fin n) 𝕜 → ℂ)) (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ) : Prop := ∀ f ∈ V, ∀ y, Uni y → l (fun x => f (x * y)) = ek (c * sup 0 y) * l f
def TpL (c : 𝕜) (V : Set (GL (Fin n) 𝕜 → ℂ)) (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ) : Prop := ∀ f ∈ V, ∀ (a b : Fin n) (z : 𝕜), a < b →
  l (li (single a b z) f) = (if a.val + 1 = b.val then 2 * Real.pi * I * dd 𝕜 * (RCLike.re (c * z) : ℝ) else 0) * l f

def ElementaryMatricesGenerateUnipotent : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ), (∀ (a b : Fin n) (z : 𝕜), a ≠ b → (ex (single a b z)).val = 1 + single a b z) ∧
  ∀ P : GL (Fin n) 𝕜 → Prop, P 1 → (∀ y (a b : Fin n) (z : 𝕜), a < b → P y → P (y * ex (single a b z))) → ∀ y, Uni y → P y
def WhittakerTypeLieAction : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (c : 𝕜) (M : List CharacterEntry) (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ), Ctk (NormalisedPrincipalSeries M) l → (IsWhittakerFunctionalOn c (NormalisedPrincipalSeries M) l → TpL c (NormalisedPrincipalSeries M) l) ∧
  (TpL c (NormalisedPrincipalSeries M) l → ∀ f ∈ NormalisedPrincipalSeries M, ∀ a b : Fin n, a < b → l (dH a b f) = (if a.val + 1 = b.val then c0 c else 0) * l f)
def WhittakerTypeOfLieType : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (c : 𝕜) (M : List CharacterEntry) (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ), Ctk (NormalisedPrincipalSeries M) l → TpL c (NormalisedPrincipalSeries M) l → IsWhittakerFunctionalOn c (NormalisedPrincipalSeries M) l
def RestrictionFunctionalDerivative : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (M : List CharacterEntry) (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ), Ctk (NormalisedPrincipalSeries M) l → ∀ F ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) M, Continuous (fun x => l (res F x)) ∧
  ∀ x e : Fin n → 𝕜, HasDerivAt (fun t : ℝ => l (res F (x + t • e))) (l (res (li (rwM e) F) x)) 0
def RestrictionOfDerivative : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (F : GL (Fin (n + 1)) 𝕜 → ℂ) (x : Fin n → 𝕜), Sm F → res (fun g => vv 0 g * F g) x = res F x ∧ ∀ (a b : Fin n) (z : 𝕜), a < b →
  res (li (single a.succ b.succ z) F) x = li (single a b z) (res F x) + res (li (rwM (Pi.single b (x a * z))) F) x
def FirstRowIntegralConvergence : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (M : List CharacterEntry) (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ), IsSelfDualMeasure μ → Ctk (NormalisedPrincipalSeries M) l → HasRestrictionDecay l (NormalisedPrincipalSeries (n := n + 1) M) (DegreeMulRankAddOne 𝕜 n) →
  (∀ F ∈ NormalisedPrincipalSeries (n := n + 1) M, Integrable (fun x => l (res F x) * ek (-(c * sup 0 (ur x)))) (Measure.pi fun _ => μ)) ∧
  ∃ (N : ℕ) (C : ℝ), ∀ F ∈ NormalisedPrincipalSeries (n := n + 1) M, ∀ B, PBk N F B → ‖FirstRowIntegral μ c l F‖ ≤ C * B
def FirstRowIntegrationByParts : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (M : List CharacterEntry) (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ), IsSelfDualMeasure μ → Ctk (NormalisedPrincipalSeries M) l → HasRestrictionDecay l (NormalisedPrincipalSeries (n := n + 1) M) (DegreeMulRankAddOne 𝕜 n) →
  ∀ F ∈ NormalisedPrincipalSeries (n := n + 1) M, ∀ (u : (Fin n → 𝕜) → 𝕜) (b : Fin n) (z : 𝕜), (∃ a, a ≠ b ∧ u = fun x => x a) ∨ (u = fun _ => 1) →
    ∫ x, l (res (li (rwM (Pi.single b (u x * z))) F) x) * ek (-(c * sup 0 (ur x))) ∂(Measure.pi fun _ => μ) =
      (if b.val = 0 then 2 * Real.pi * I * dd 𝕜 * ∫ x, (RCLike.re (c * (u x * z)) : ℝ) * (l (res F x) * ek (-(c * sup 0 (ur x)))) ∂(Measure.pi fun _ => μ) else 0)
def FirstRowIntegralWhittakerType : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (M : List CharacterEntry) (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ), IsSelfDualMeasure μ → Ctk (NormalisedPrincipalSeries M) l → IsWhittakerFunctionalOn c (NormalisedPrincipalSeries M) l → HasRestrictionDecay l (NormalisedPrincipalSeries (n := n + 1) M) (DegreeMulRankAddOne 𝕜 n) →
  ∀ J : (GL (Fin (n + 1)) 𝕜 → ℂ) →ₗ[ℂ] ℂ, (∀ F ∈ NormalisedPrincipalSeries (n := n + 1) M, J F = FirstRowIntegral μ c l F) → TpL c (NormalisedPrincipalSeries (n := n + 1) M) J
def St_hint : Prop := ∀ (X : Type) [MeasurableSpace X] (ν : Measure X) (F : X → ℂ → ℂ) (b : X → ℝ) (s₀ : ℂ) (ε : ℝ), 0 < ε → Integrable b ν →
  (∀ s ∈ Metric.ball s₀ ε, AEStronglyMeasurable (fun x => F x s) ν) → (∀ x, DifferentiableOn ℂ (F x) (Metric.ball s₀ ε)) →
  (∀ x, ∀ s ∈ Metric.ball s₀ ε, ‖F x s‖ ≤ b x) → DifferentiableAt ℂ (fun s => ∫ x, F x s ∂ν) s₀
def FirstRowIntegralHolomorphic : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (l : List CharacterEntry → (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ), IsSelfDualMeasure μ → IsLam μ c l → ∀ (L : List CharacterEntry) (v : Fin (n + 1) → ℂ) (F : ℂ → GL (Fin (n + 1)) 𝕜 → ℂ), HS F →
  (∀ s, F s ∈ NormalisedPrincipalSeries (auxiliaryItem₄ L (s • v))) → ∀ (s₀ : ℂ) (ε : ℝ) (N : ℕ) (C : ℝ), 0 < ε → (∀ s ∈ Metric.ball s₀ ε, ∀ f ∈ NormalisedPrincipalSeries (n := n + 1) (auxiliaryItem₄ L (s • v)), ∀ B, PBk N f B →
    ∀ x, ‖l (auxiliaryItem₄ L (s • v)) (res f x)‖ ≤ C * B * nx x ^ (-DegreeMulRankAddOne 𝕜 n)) → DifferentiableAt ℂ (fun s => FirstRowIntegral μ c (l (auxiliaryItem₄ L (s • v))) (F s)) s₀
def UnipotentCoordinatesSplitting : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ), SigmaFinite μ →
  ∃ e : ({p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → 𝕜) ≃ᵐ (Fin n → 𝕜) × ({p : Fin n × Fin n // p.1 < p.2} → 𝕜),
    MeasurePreserving e (Measure.pi fun _ => μ) ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) ∧
    ∀ y, nN y = dlo (nN (e y).2) * ur (e y).1 ∧ wl (n + 1) * nN y = up (Nat.le_succ n) (wl n * nN (e y).2) * sg (n + 1) * ur (e y).1 ∧
      sup 0 (nN y) = sup 0 (nN (e y).2) + sup 0 (ur (e y).1)
def FirstRowIntegralEqJacquetIntegral : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (l : List CharacterEntry → (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ), IsSelfDualMeasure μ → IsLam μ c l → ∀ M, ∀ F ∈ NormalisedPrincipalSeries (n := n + 1) M,
  Integrable (fun x => F (wl (n + 1) * nN x) * ek (-(c * sup 0 (nN x)))) (Measure.pi fun _ => μ) →
    FirstRowIntegral μ c (l M) F = UnipotentIntegral₂ μ fun y => F (wl (n + 1) * y) * ek (-(c * sup 0 y))

end GeneralLinearForms.JacquetFunctionals
