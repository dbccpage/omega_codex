import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.LocalRankinSelberg
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.ThreeLinesBanachRepresentations

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

section
variable {𝕜 : Type} [RCLike 𝕜] {n r N : ℕ}
def bn (x : GL (Fin n) 𝕜) : ℝ := 1 + ∑ a, ∑ b, (‖x.val a b‖ + ‖x.inv a b‖)
def lw (x : GL (Fin r) 𝕜) (Y : Fin r → Fin (N + 1 - r - 1) → 𝕜) : GL (Fin N) 𝕜 := gm fun i j =>
  if hi : i.val < r then (if hj : j.val < r then x.inv ⟨r - 1 - j.val, by omega⟩ ⟨r - 1 - i.val, by omega⟩ else 0)
  else if hj : j.val < r then -∑ c, Y c ⟨N - 1 - i.val, by omega⟩ * x.inv ⟨r - 1 - j.val, by omega⟩ c else if i = j then 1 else 0
end

def FieldWithSingleComplexPlace : Prop := ∃ (k : Type) (_ : Field k) (_ : NumberField k), Nonempty (UniformInfinitePlaces k ℂ Unit)
def CutoffKernelAtOnePlace : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → (∃ (k : Type) (_ : Field k) (_ : NumberField k), Nonempty (UniformInfinitePlaces k 𝕜 Unit)) →
  ∀ (m : ℕ) (c : ℤ) (r : ℕ) (ε : ℝ), c ≠ 0 → 0 < ε → ∃ (β : GL (Fin (m + 1)) 𝕜 → ℝ) (κ : GL (Fin (m + 1)) 𝕜 → ℂ) (a : GL (Fin m) 𝕜 → ℂ),
  Measurable β ∧ (∀ x, 0 ≤ β x) ∧ (∀ x, β x ≠ 0 → ∀ i j, ‖(x.val - 1) i j‖ ≤ ε) ∧ IGc μ (fun x => (β x : ℂ)) ∧ GeneralLinearIntegral μ (fun x => (β x : ℂ)) = 1 ∧ Measurable κ ∧ IGc μ (fun x => κ x * (bn x ^ r : ℝ)) ∧
  Continuous a ∧ a 1 = 1 ∧ (∀ u h, Uni u → a (u * h) = ek ((c : 𝕜) * sup 0 u) * a h) ∧
  (∀ h, a h ≠ 0 → ∃ u σ, ∃ t : ℝ, Uni u ∧ (∀ i j, ‖(σ.val - 1) i j‖ ≤ ε) ∧ h = u * σ ∧ 0 ≤ t ∧ a σ = t) ∧
  ∀ (W : GL (Fin (m + 1)) 𝕜 → ℂ) (C : ℝ), Continuous W → (∀ x, ‖W x‖ ≤ C * bn x ^ r) → (∀ u x, Uni u → W (u * x) = ek ((c : 𝕜) * sup 0 u) * W x) →
    ∀ h, GeneralLinearIntegral μ (fun x => W (up m.le_succ h * x) * κ x) = a h * GeneralLinearIntegral μ fun x => W x * β x
def InverseTransposeBlockMatrixIdentity : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (N r : ℕ), r ≤ N → ∀ (x : GL (Fin r) 𝕜) (Y : Fin r → Fin (N + 1 - r - 1) → 𝕜),
  wl (N + 1) * transposeInverse₃ (sg (N + 1) ^ r * hY x Y) = up N.le_succ (lw x Y) * (wl (N + 1) * sg (N + 1) ^ r)
def St_bI : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (N r : ℕ), r ≤ N → ∀ (ν : Measure (GL (Fin r) 𝕜)), NuK ν →
  ∀ (W' : GL (Fin r) 𝕜 → ℂ) (s₁ : ℂ) (c : 𝕜), Continuous W' → W' 1 ≠ 0 → ∃ ε : ℝ, 0 < ε ∧ ∀ a : GL (Fin N) 𝕜 → ℂ, Continuous a → a 1 = 1 → (∀ u h, Uni u → a (u * h) = ek (c * sup 0 u) * a h) →
  (∀ h, a h ≠ 0 → ∃ u σ, ∃ t : ℝ, Uni u ∧ (∀ i j, ‖(σ.val - 1) i j‖ ≤ ε) ∧ h = u * σ ∧ 0 ≤ t ∧ a σ = t) →
  (∀ s, Integrable (fun p : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (N + 1 - r - 1) → 𝕜) => inI (fun x => a (lw x p.2) * W' x * mp x.val.det s) p.1.1 p.1.2)
    ((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (N + 1 - r - 1)))) ∧
  Differentiable ℂ (fun s => ∫ p : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (N + 1 - r - 1) → 𝕜), inI (fun x => a (lw x p.2) * W' x * mp x.val.det s) p.1.1 p.1.2
    ∂((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (N + 1 - r - 1)))) ∧
  ∫ p : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (N + 1 - r - 1) → 𝕜), inI (fun x => a (lw x p.2) * W' x * mp x.val.det s₁) p.1.1 p.1.2
    ∂((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (N + 1 - r - 1))) ≠ 0
def St_nz : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n : ℕ) (c : 𝕜) (L : List CharacterEntry), c ≠ 0 → L.length = n →
  ∃ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, Wf μ c L f 1 ≠ 0
def St_bas : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → (∃ (k : Type) (_ : Field k) (_ : NumberField k), Nonempty (UniformInfinitePlaces k 𝕜 Unit)) →
  ∀ (n r : ℕ) (hr : r < n) (ν : Measure (GL (Fin r) 𝕜)), NuK ν → ∀ (β X : List CharacterEntry) (W : GL (Fin n) 𝕜 → ℂ) (s₁ : ℂ) (p : ℕ), β.length = n → X.length = r → IsWhittakerTypeWithGauges 1 W → GG μ (MonoidHom.id _) β W → (∃ g, W g ≠ 0) →
  GaussianGammaProductRight 𝕜 (ArchimedeanWhittaker.entrySums β X) s₁ ≠ 0 → (p : ℕ∞) ≤ analyticOrderAt (GaussianGammaProductLeft 𝕜 (ArchimedeanWhittaker.entrySums β X)) s₁ → ∃ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r) X, ∃ y, Pol (ze μ ν hr.le (fun g => W (g * y)) (Wf μ (-1) X f)) s₁ p
def LocalIntegralPole : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → (∃ (k : Type) (_ : Field k) (_ : NumberField k), Nonempty (UniformInfinitePlaces k 𝕜 Unit)) →
  ∀ (n m : ℕ) (h : m ≤ n) (ν : Measure (GL (Fin m) 𝕜)), NuK ν → ∀ (β L₁ X : List CharacterEntry) (W : GL (Fin n) 𝕜 → ℂ) (s₁ : ℂ) (p : ℕ), β.length = n → (L₁ ++ X).length = m → X.length < n → IsWhittakerTypeWithGauges 1 W → GG μ (MonoidHom.id _) β W →
  (∃ g, W g ≠ 0) → GaussianGammaProductRight 𝕜 (ArchimedeanWhittaker.entrySums β X) s₁ ≠ 0 → (p : ℕ∞) ≤ analyticOrderAt (GaussianGammaProductLeft 𝕜 (ArchimedeanWhittaker.entrySums β X)) s₁ → ∃ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := m) (L₁ ++ X), ∃ y, ∃ Φ : (Fin m → 𝕜) → ℂ,
    ((m < n ∧ Φ = fun _ => 1) ∨ (m = n ∧ ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ Φ 0 = 0)) ∧ Pol (zetaWithLastRowTest μ ν h (fun g => W (g * y)) (Wf μ (-1) (L₁ ++ X) f) Φ) s₁ p

end GeneralLinearForms.ArchimedeanParameters
