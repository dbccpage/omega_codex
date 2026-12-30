import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.GammaReflection
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Unfolding
import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.InductiveStep

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

open GeneralLinearForms.JacquetFunctionals

section
variable (μ : Measure ℝ) {n₁ n₂ : ℕ}
def P2 (L₂ : List CharacterEntry) (f : GL (Fin (n₁ + n₂)) ℝ → ℂ) (g : GL (Fin (n₁ + n₂)) ℝ) : ℂ := lam μ 1 L₂ fun m₂ : GL (Fin n₂) ℝ => f (bl (1 : GL (Fin n₁) ℝ) m₂ * g) * mp m₂.val.det ((n₁ : ℂ) / 2)
def BlockJacquetFunctional (L₁ L₂ : List CharacterEntry) (f : GL (Fin (n₁ + n₂)) ℝ → ℂ) (g : GL (Fin (n₁ + n₂)) ℝ) : ℂ := lam μ 1 L₁ fun m₁ : GL (Fin n₁) ℝ => P2 μ L₂ f (bl m₁ (1 : GL (Fin n₂) ℝ) * g) * mp m₁.val.det (-(n₂ : ℂ) / 2)
def blockSwap₃ (n₁ n₂ : ℕ) : GL (Fin (n₁ + n₂)) ℝ := (bl (wl n₁) (wl n₂))⁻¹ * wl (n₁ + n₂)
def lowerLeftEntry (v : Fin n₂ → Fin n₁ → ℝ) : ℝ := ∑ a, ∑ b, if a.val + 1 = n₂ ∧ b.val = 0 then v a b else 0
def ConcatenatedJacquetIntegral (L₁ L₂ : List CharacterEntry) (f : GL (Fin (n₁ + n₂)) ℝ → ℂ) : ℂ := ∫ v, BlockJacquetFunctional μ L₁ L₂ f (lo v * blockSwap₃ n₁ n₂) * ek (-lowerLeftEntry v) ∂muM μ n₂ n₁
end
def ap (n₁ : ℕ) (e₁ e₂ : ℕ → ℝ) (k : ℕ) : ℝ := if k < n₁ then e₁ k else e₂ (k - n₁)
def TorusBoundWithoutRootDecay (μ : Measure ℝ) (n : ℕ) (L : List CharacterEntry) (e : ℕ → ℝ) : Prop := ∃ (K : ℕ) (C : ℝ), ∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) L, ∀ B, PBk K f B → ∀ (y : GL (Fin n) ℝ) (t : Fin n → ℝˣ) (o : GL (Fin n) ℝ),
  Uni y → IsUnitaryGL o → ‖Wf μ 1 L f (y * dg t * o)‖ ≤ C * B * ∏ i : Fin n, md (t i).val ^ (e i.val + ((n : ℝ) - 1) / 2 - i.val)

def TorusBoundOfWithoutRootDecay : Prop := ∀ μ : Measure ℝ, IsSelfDualMeasure μ → ∀ (n : ℕ) (L : List CharacterEntry) (e : ℕ → ℝ), TorusBoundWithoutRootDecay μ n L e → TpB μ n L e
def St_rs2 : Prop := ∀ (n₁ n₂ : ℕ) (L₁ L₂ : List CharacterEntry), L₁.length = n₁ → L₂.length = n₂ → (∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂), (∀ u g, f (hi u * g) = f g) ∧
    (∀ g, (fun m₂ : GL (Fin n₂) ℝ => f (bl (1 : GL (Fin n₁) ℝ) m₂ * g) * mp m₂.val.det ((n₁ : ℂ) / 2)) ∈ NormalisedPrincipalSeries L₂) ∧
    ∀ (y : GL (Fin n₁) ℝ) (t : Fin n₁ → ℝˣ) g, Uni y → f (bl (y * dg t) (1 : GL (Fin n₂) ℝ) * g) = (∏ i : Fin n₁, ch (L₁.getD i 0) (t i) * mp (t i).val (((n₁ : ℂ) - 1) / 2 - i.val + (n₂ : ℂ) / 2)) * f g) ∧
  ∀ N : ℕ, ∃ (A : ℝ) (r : ℕ), ∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂), ∀ B, PBk N f B → ∀ (g : GL (Fin (n₁ + n₂)) ℝ) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → PBk N (fun m₂ : GL (Fin n₂) ℝ => f (bl (1 : GL (Fin n₁) ℝ) m₂ * g) * mp m₂.val.det ((n₁ : ℂ) / 2)) (A * C ^ r * B)
def ConcatenatedPartialIntegralSmooth : Prop := ∀ μ : Measure ℝ, IsSelfDualMeasure μ → ∀ (n₁ n₂ : ℕ) (L₁ L₂ : List CharacterEntry), L₁.length = n₁ → L₂.length = n₂ → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂), Sm (P2 μ L₂ f) ∧ (∀ X, li X (P2 μ L₂ f) = P2 μ L₂ (li X f)) ∧ (∀ u g, P2 μ L₂ f (hi u * g) = P2 μ L₂ f g) ∧
  (∀ g, (fun m₁ : GL (Fin n₁) ℝ => P2 μ L₂ f (bl m₁ (1 : GL (Fin n₂) ℝ) * g) * mp m₁.val.det (-(n₂ : ℂ) / 2)) ∈ NormalisedPrincipalSeries L₁) ∧
  ∀ (m₂ : GL (Fin n₂) ℝ) (g : GL (Fin (n₁ + n₂)) ℝ), P2 μ L₂ f (bl (1 : GL (Fin n₁) ℝ) m₂ * g) = mp m₂.val.det (-(n₁ : ℂ) / 2) * Wf μ 1 L₂ (fun m : GL (Fin n₂) ℝ => f (bl (1 : GL (Fin n₁) ℝ) m * g) * mp m.val.det ((n₁ : ℂ) / 2)) m₂
def ConcatenationTorusBound : Prop := ∀ μ : Measure ℝ, IsSelfDualMeasure μ → ∀ (n₁ n₂ : ℕ) (L₁ L₂ : List CharacterEntry), L₁.length = n₁ → L₂.length = n₂ → ∀ e₁ e₂ : ℕ → ℝ, TorusBoundWithoutRootDecay μ n₁ L₁ e₁ → TorusBoundWithoutRootDecay μ n₂ L₂ e₂ → ∃ (K : ℕ) (C : ℝ), ∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂), ∀ B, PBk K f B →
  Continuous (BlockJacquetFunctional μ L₁ L₂ f) ∧ ∀ (y : GL (Fin (n₁ + n₂)) ℝ) (t : Fin (n₁ + n₂) → ℝˣ) (o : GL (Fin (n₁ + n₂)) ℝ), Uni y → IsUnitaryGL o →
    ‖BlockJacquetFunctional μ L₁ L₂ f (y * dg t * o)‖ ≤ C * B * ∏ i : Fin (n₁ + n₂), md (t i).val ^ (ap n₁ e₁ e₂ i.val + (((n₁ + n₂ : ℕ) : ℝ) - 1) / 2 - i.val)
def St_sph : Prop := ∀ (n : ℕ) (E : ℕ → ℝ), ∃ f₀ ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) (List.ofFn fun i : Fin n => ((0 : ℤ), (E i.val : ℂ))), ∀ (y : GL (Fin n) ℝ) (t : Fin n → ℝˣ) (o : GL (Fin n) ℝ), Uni y → IsUnitaryGL o →
  f₀ (y * dg t * o) = ((∏ i : Fin n, md (t i).val ^ (E i.val + ((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ)
def UnipotentRadicalCoordinates : Prop := ∀ μ : Measure ℝ, SigmaFinite μ → μ.IsAddHaarMeasure → ∀ n₁ n₂ : ℕ, ∃ e : ({p : Fin (n₁ + n₂) × Fin (n₁ + n₂) // p.1 < p.2} → ℝ) ≃ᵐ
    (({p : Fin n₁ × Fin n₁ // p.1 < p.2} → ℝ) × ({p : Fin n₂ × Fin n₂ // p.1 < p.2} → ℝ)) × (Fin n₂ → Fin n₁ → ℝ),
  MeasurePreserving e (Measure.pi fun _ => μ) (((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)).prod (muM μ n₂ n₁)) ∧
  ∀ y, wl (n₁ + n₂) * nN y = bl (wl n₁ * nN (e y).1.1) (wl n₂ * nN (e y).1.2) * lo (e y).2 * blockSwap₃ n₁ n₂ ∧ sup 0 (nN y) = sup 0 (nN (e y).1.1) + sup 0 (nN (e y).1.2) + lowerLeftEntry (e y).2
def RadicalIntegralConvergence : Prop := ∀ μ : Measure ℝ, IsSelfDualMeasure μ → ∀ (n₁ n₂ : ℕ) (e₁ e₂ : ℕ → ℝ), (∀ a b, a < b → b < n₁ → e₁ a < e₁ b) → (∀ a b, a < b → b < n₂ → e₂ a < e₂ b) → (∀ a b, a < n₁ → b < n₂ → e₂ b < e₁ a) → ∃ C : ℝ,
  ∀ Φ : GL (Fin (n₁ + n₂)) ℝ → ℝ≥0∞, Measurable Φ → (∀ (y : GL (Fin (n₁ + n₂)) ℝ) (t : Fin (n₁ + n₂) → ℝˣ) (o : GL (Fin (n₁ + n₂)) ℝ), Uni y → IsUnitaryGL o →
      Φ (y * dg t * o) ≤ ENNReal.ofReal (∏ i : Fin (n₁ + n₂), md (t i).val ^ (ap n₁ e₁ e₂ i.val + (((n₁ + n₂ : ℕ) : ℝ) - 1) / 2 - i.val))) →
    ∀ (y : GL (Fin (n₁ + n₂)) ℝ) (t : Fin (n₁ + n₂) → ℝˣ) (o : GL (Fin (n₁ + n₂)) ℝ), Uni y → IsUnitaryGL o → ∫⁻ v, Φ (lo v * blockSwap₃ n₁ n₂ * (y * dg t * o)) ∂muM μ n₂ n₁ ≤
      ENNReal.ofReal (C * ∏ i : Fin (n₁ + n₂), md (t i).val ^ (ap n₂ e₂ e₁ i.val + (((n₁ + n₂ : ℕ) : ℝ) - 1) / 2 - i.val))
