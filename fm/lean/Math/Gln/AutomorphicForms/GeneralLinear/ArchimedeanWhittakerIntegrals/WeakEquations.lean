import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinTransforms

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanWhittakerIntegrals
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet

def St_Mc : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (X : Type) [MeasurableSpace X] (α : Measure X) [SFinite α]
  (l : X → 𝕜ˣ) (u : X → ℂ) (k : 𝕜ˣ → ℂ), Measurable l → IsRapidDecayAtZeroAndInfinity k → ∀ σ : ℝ, Integrable (fun x => u x * (md (l x).val ^ σ : ℝ)) α →
  Continuous (fun a : 𝕜ˣ => ∫ x, u x * k (a * l x) ∂α) ∧ (∃ C, ∀ a : 𝕜ˣ, ‖∫ x, u x * k (a * l x) ∂α‖ ≤ C * md a.val ^ σ) ∧
  ∀ z : CharacterEntry, z.2.re = σ → IUc μ (fun a => (∫ x, u x * k (a * l x) ∂α) / ch z a) ∧
    UnitsMellinTransform μ (fun a => ∫ x, u x * k (a * l x) ∂α) z = (∫ x, u x * ch z (l x) ∂α) * UnitsMellinTransform μ k z
def EntireOfWeakEquation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
  (α : Measure X) (β : Measure Y) [SFinite α] [SFinite β] (l : X → 𝕜ˣ) (l' : Y → 𝕜ˣ) (u : X → ℂ) (v : Y → ℂ) (kL kR : 𝕜ˣ → ℂ) (σ₀ : ℝ), Measurable l → Measurable l' →
  IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR → (∀ σ : ℝ, σ₀ < σ → Integrable (fun x => u x * (md (l x).val ^ σ : ℝ)) α) → (∀ σ : ℝ, σ < -σ₀ → Integrable (fun y => v y * (md (l' y).val ^ σ : ℝ)) β) →
  (∀ a : 𝕜ˣ, ∫ x, u x * kL (a * l x) ∂α = ∫ y, v y * kR (a * l' y) ∂β) → ∀ i : ℤ, ∃ E, IsEntireBoundedInStrips E ∧
    (∀ s : ℂ, σ₀ < s.re → (∫ x, u x * ch (i, s) (l x) ∂α) * UnitsMellinTransform μ kL (i, s) = E s) ∧ ∀ s : ℂ, s.re < -σ₀ → (∫ y, v y * ch (i, s) (l' y) ∂β) * UnitsMellinTransform μ kR (i, s) = E s
def WeakEquationOfEntire : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
  (α : Measure X) (β : Measure Y) [SFinite α] [SFinite β] (l : X → 𝕜ˣ) (l' : Y → 𝕜ˣ) (u : X → ℂ) (v : Y → ℂ) (kL kR : 𝕜ˣ → ℂ) (σ₀ : ℝ) (i : ℤ) (E : ℂ → ℂ),
  Measurable l → Measurable l' → IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR → (∀ w t : 𝕜ˣ, ‖w.val‖ = 1 → kL (w * t) = ch (i, 0) w * kL t ∧ kR (w * t) = ch (i, 0) w * kR t) →
  (∀ σ : ℝ, σ₀ < σ → Integrable (fun x => u x * (md (l x).val ^ σ : ℝ)) α) → (∀ σ : ℝ, σ < -σ₀ → Integrable (fun y => v y * (md (l' y).val ^ σ : ℝ)) β) → IsEntireGaussianDecay E →
  (∀ s : ℂ, σ₀ < s.re → (∫ x, u x * ch (i, s) (l x) ∂α) * UnitsMellinTransform μ kL (i, s) = E s) → (∀ s : ℂ, s.re < -σ₀ → (∫ y, v y * ch (i, s) (l' y) ∂β) * UnitsMellinTransform μ kR (i, s) = E s) →
  ∀ a : 𝕜ˣ, ∫ x, u x * kL (a * l x) ∂α = ∫ y, v y * kR (a * l' y) ∂β
def ListKernelWeight : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (i : ℤ) (k₀ : 𝕜ˣ → ℂ) (L : List CharacterEntry), L ≠ [] →
  ∀ w t : 𝕜ˣ, ‖w.val‖ = 1 → leftListKernel μ i k₀ L (w * t) = ch (i, 0) w * leftListKernel μ i k₀ L t ∧ rightListKernel μ i k₀ L (w * t) = ch (i, 0) w * rightListKernel μ i k₀ L t

end GeneralLinearForms.ArchimedeanWhittakerIntegrals
