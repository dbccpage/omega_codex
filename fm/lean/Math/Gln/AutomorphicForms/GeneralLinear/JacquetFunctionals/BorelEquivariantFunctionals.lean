import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.LastColumnCell

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.ArchimedeanWhittakerIntegrals
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def IsBorelEquivariantFunctional (L : List CharacterEntry) (V : Set (GL (Fin n) 𝕜 → ℂ)) (ℓ : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ) : Prop := ∀ f ∈ V, ∀ (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ), Uni y →
  ℓ (fun x => f (x * (y * dg t))) = (∏ i : Fin n, ch (L.getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val)) * ℓ f
def functionalRightTranslate (ℓ : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ) (f : GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜) : ℂ := ℓ fun x => f (x * g)
def transpositionMatrix₂ (p q : Fin n) : GL (Fin n) 𝕜 := pm (Equiv.swap p q)
def iv (p q : Fin n) (t y : 𝕜) : GL (Fin n) 𝕜 := gm fun a b => if a = p ∧ b = p then star y / ((‖t‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : 𝕜) else if a = p ∧ b = q then -star t / ((‖t‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : 𝕜)
  else if a = q ∧ b = p then t else if a = q ∧ b = q then y else if a = b then 1 else 0
section
variable [MeasurableSpace 𝕜] (μ : Measure 𝕜)
def IsNormalizedRadialCutoff (ρ : ℝ → ℝ) : Prop := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ ∧ (∀ r, ρ r ≠ 0 → 1 / 2 ≤ r ∧ r ≤ 2) ∧ UnitsIntegral μ (fun a : 𝕜ˣ => (ρ ‖a.val‖ : ℂ)) = 1
def rankOneRadialIntegral (p q : Fin n) (ρ : ℝ → ℝ) (f : GL (Fin n) 𝕜 → ℂ) (t : 𝕜) : ℂ := ∫ y, f (iv p q t y) * ρ √(‖t‖ ^ 2 + ‖y‖ ^ 2) ∂μ
def NormalizedTateIntegral (ψ : 𝕜 → ℂ) (χ : CharacterEntry) : ℂ := if 0 < χ.2.re then iL 𝕜 χ * Z1 μ ψ χ else iR 𝕜 χ * Z1 μ (F1 μ ψ) (-χ.1, 1 - χ.2)
def Ell (p q : Fin n) (ρ : ℝ → ℝ) (χ : CharacterEntry) (f : GL (Fin n) 𝕜 → ℂ) : ℂ := NormalizedTateIntegral μ (rankOneRadialIntegral μ p q ρ f) χ
end
def swL (n : ℕ) (p q : Fin n) (L : List CharacterEntry) : List CharacterEntry := List.ofFn fun i : Fin n => L.getD (Equiv.swap p q i) 0

def FirstOrderTaylorSmoothNorm : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry) (R : ℝ) (N : ℕ), ∃ A δ : ℝ, 0 < δ ∧ ∀ M, IsNearExponentList n L R M → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) M, ∀ B (y : GL (Fin n) 𝕜) (ε : ℝ),
  0 ≤ ε → ε ≤ δ → (∀ a b, ‖(y.val - 1) a b‖ ≤ ε) → PBk (N + 2) f B → PBk N (fun x => f (x * y) - f x - li (y.val - 1) f x) (A * ε ^ 2 * B)
def SmoothOfTaylorClosedFamily : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (ι : Type) (F : ι → GL (Fin n) 𝕜 → ℂ) (d : ι → Fin n × Fin n × Bool → ι), ((RCLike.I : 𝕜) = 0 → ∀ i a b, F (d i (a, b, true)) = 0) → (∀ i (g : GL (Fin n) 𝕜), ∃ C δ : ℝ, 0 < δ ∧ ∀ y : GL (Fin n) 𝕜, (∀ a b, ‖(y.val - 1) a b‖ ≤ δ) →
    ‖F i (g * y) - F i g - ∑ a, ∑ b, ((RCLike.re ((y.val - 1) a b) : ℝ) * F (d i (a, b, false)) g + (RCLike.im ((y.val - 1) a b) : ℝ) * F (d i (a, b, true)) g)‖ ≤ C * (∑ a, ∑ b, ‖(y.val - 1) a b‖) ^ 2) →
  ∀ i, Sm (F i) ∧ ∀ p, fld p (F i) = F (d i p)
def BorelFunctionalIntertwiningMap : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L' L : List CharacterEntry) (ℓ : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ), Ctk (NormalisedPrincipalSeries L') ℓ → IsBorelEquivariantFunctional L (NormalisedPrincipalSeries L') ℓ → ∀ f ∈ NormalisedPrincipalSeries L', functionalRightTranslate ℓ f ∈ NormalisedPrincipalSeries L ∧ (∀ w, wordDerivative w (functionalRightTranslate ℓ f) = functionalRightTranslate ℓ (wordDerivative w f)) ∧
  ∀ g : GL (Fin n) 𝕜, (functionalRightTranslate ℓ fun x => f (x * g)) = fun x => functionalRightTranslate ℓ f (x * g)
def JacquetFunctionalProportional : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (L' L : List CharacterEntry) (ℓ : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ), IsSelfDualMeasure μ → c ≠ 0 → Ctk (NormalisedPrincipalSeries L') ℓ → IsBorelEquivariantFunctional L (NormalisedPrincipalSeries L') ℓ → ∃ a : ℂ, ∀ f ∈ NormalisedPrincipalSeries L', lam μ c L (functionalRightTranslate ℓ f) = a * lam μ c L' f ∧
  Wf μ c L (functionalRightTranslate ℓ f) = a • Wf μ c L' f
def JointContinuityOfEntireFamily : Prop := ∀ (X : Type) [TopologicalSpace X] (Φ : ℂ → X → ℂ), (∀ x, Differentiable ℂ fun s => Φ s x) → (∀ s, Continuous (Φ s)) →
  (∀ s₀ x₀, ∃ M : ℝ, ∀ᶠ p : ℂ × X in 𝓝 (s₀, x₀), ‖Φ p.1 p.2‖ ≤ M) → Continuous fun p : ℂ × X => Φ p.1 p.2
def St_psi : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (p q : Fin n) (ρ : ℝ → ℝ), μ.IsAddHaarMeasure → p.val + 1 = q.val → IsNormalizedRadialCutoff μ ρ → (∀ f : GL (Fin n) 𝕜 → ℂ, Sm f → IsSmoothCompactlySupported (rankOneRadialIntegral μ p q ρ f) ∧ ∀ t, 2 < ‖t‖ → rankOneRadialIntegral μ p q ρ f t = 0) ∧
  ∀ (L : List CharacterEntry) (R : ℝ) (K : ℕ), ∃ C : ℝ, ∀ M, IsNearExponentList n L R M → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) M, ∀ B, PBk K f B → ∀ j ≤ K, ∀ t, ‖iteratedFDeriv ℝ j (rankOneRadialIntegral μ p q ρ f) t‖ ≤ C * B
def TateZetaBumpBound : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (R : ℝ), IsSelfDualMeasure μ → ∃ (K : ℕ) (C : ℝ), ∀ (ψ : 𝕜 → ℂ) (χ : CharacterEntry) (B : ℝ), IsSmoothCompactlySupported ψ → (∀ t, 2 < ‖t‖ → ψ t = 0) →
  (∀ j ≤ K, ∀ t, ‖iteratedFDeriv ℝ j ψ t‖ ≤ B) → |(χ.1 : ℝ)| ≤ R → ‖χ.2‖ ≤ R → ‖NormalizedTateIntegral μ ψ χ‖ ≤ C * B
def TateZetaBumpEntire : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (ψ : ℂ → 𝕜 → ℂ) (i : ℤ) (z a : ℂ), (∀ s, IsSmoothCompactlySupported (ψ s) ∧ ∀ t, 2 < ‖t‖ → ψ s t = 0) →
  (∀ t, Differentiable ℂ fun s => ψ s t) → (∀ (K : ℕ) (s₀ : ℂ), ∃ B : ℝ, ∀ᶠ s in 𝓝 s₀, ∀ j ≤ K, ∀ t, ‖iteratedFDeriv ℝ j (ψ s) t‖ ≤ B) → Differentiable ℂ fun s => NormalizedTateIntegral μ (ψ s) (i, z + s * a)

end GeneralLinearForms.JacquetFunctionals
