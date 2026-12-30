import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.CutoffKernel

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

section
variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
def pw (𝕜 : Type) [RCLike 𝕜] (N r : ℕ) : GL (Fin (N + 1)) 𝕜 := wl (N + 1) * sg (N + 1) ^ r
def yg (r : ℕ) (y₀ g : GL (Fin (N + 1)) 𝕜) : GL (Fin (N + 1)) 𝕜 := (pw 𝕜 N r)⁻¹ * transposeInverse₃ g * pw 𝕜 N r * y₀
def TransposeInverseTranslate (r : ℕ) (W : GL (Fin (N + 1)) 𝕜 → ℂ) (y₀ g : GL (Fin (N + 1)) 𝕜) : ℂ := W (wl (N + 1) * transposeInverse₃ g * pw 𝕜 N r * y₀)
end

def AuxiliaryWhittakerModerateGrowth : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (N r : ℕ), r ≤ N → ∀ (W : GL (Fin (N + 1)) 𝕜 → ℂ) (y₀ : GL (Fin (N + 1)) 𝕜), IsWhittakerTypeWithGauges 1 W →
  Continuous (TransposeInverseTranslate r W y₀) ∧ (∀ u x, Uni u → TransposeInverseTranslate r W y₀ (u * x) = ek (((-1 : ℤ) : 𝕜) * sup 0 u) * TransposeInverseTranslate r W y₀ x) ∧ (∃ (C : ℝ) (q : ℕ), ∀ x, ‖TransposeInverseTranslate r W y₀ x‖ ≤ C * bn x ^ q) ∧
  Continuous (yg r y₀) ∧ (∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ g, HasEntriesBoundedBy (C₀ * bn g) (yg r y₀ g)) ∧
  ∀ (x : GL (Fin r) 𝕜) (Y : Fin r → Fin (N + 1 - r - 1) → 𝕜) g, W (sg (N + 1) ^ r * hY x Y * yg r y₀ g) = TransposeInverseTranslate r W y₀ (up N.le_succ (lw x Y) * g)
def LocalMeanNonvanishing : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n : ℕ) (V : GL (Fin n) 𝕜 → ℂ), Continuous V → V 1 ≠ 0 →
  ∃ ε : ℝ, 0 < ε ∧ ∀ β : GL (Fin n) 𝕜 → ℝ, Measurable β → (∀ x, 0 ≤ β x) → (∀ x, β x ≠ 0 → ∀ i j, ‖(x.val - 1) i j‖ ≤ ε) → IGc μ (fun x => (β x : ℂ)) → GeneralLinearIntegral μ (fun x => (β x : ℂ)) = 1 →
    GeneralLinearIntegral μ (fun x => V x * β x) ≠ 0
def FarLeftKernelIntegralIdentity : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (N r : ℕ) (hr : r < N + 1) (ν : Measure (GL (Fin r) 𝕜)), NuK ν →
  ∀ (T : Multiset CharacterEntry) (e : ℂ) (W : GL (Fin (N + 1)) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) σ E, Fam μ ν hr T e W W' σ E → IsWhittakerTypeWithGauges 1 W → Continuous W' →
  ∀ (y₀ : GL (Fin (N + 1)) 𝕜) (κ : GL (Fin (N + 1)) 𝕜 → ℂ) (a : GL (Fin N) 𝕜 → ℂ) (cV : ℂ) (q : ℕ) (s : ℂ)
    (G : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (N + 1 - r - 1) → 𝕜) → ℝ), Measurable κ → IGc μ (fun x => κ x * (bn x ^ q : ℝ)) → Continuous a →
  (∀ h, GeneralLinearIntegral μ (fun x => TransposeInverseTranslate r W y₀ (up N.le_succ h * x) * κ x) = a h * cV) → s.re < -σ → Integrable G ((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (N + 1 - r - 1))) →
  (∀ y (B : ℝ), 1 ≤ B → HasEntriesBoundedBy B y → ∀ p, IsUnitaryGL p.1.1 → ‖inI (dualZetaInnerIntegrand (fun g => W (g * y)) (fun g => W' (g * 1)) s p.2) p.1.1 p.1.2‖ ≤ B ^ q * G p) →
  GeneralLinearIntegral μ (fun g => κ g * E (yg r y₀ g) 1 s) = e * GaussianGammaProductRight 𝕜 T s * cV *
    ∫ p : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (N + 1 - r - 1) → 𝕜), inI (fun x => a (lw x p.2) * W' x * mp x.val.det (s - (((N + 1 : ℕ) : ℂ) - r) / 2)) p.1.1 p.1.2
      ∂((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (N + 1 - r - 1)))
def KernelIntegralInStrip : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (N r : ℕ) (hr : r < N + 1) (ν : Measure (GL (Fin r) 𝕜)), NuK ν →
  ∀ (T : Multiset CharacterEntry) (e : ℂ) (W : GL (Fin (N + 1)) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) σ E, Fam μ ν hr T e W W' σ E → IsWhittakerTypeWithGauges 1 W →
  ∀ (y₀ : GL (Fin (N + 1)) 𝕜) (κ : GL (Fin (N + 1)) 𝕜 → ℂ) (q : ℕ) (a b C : ℝ), Measurable κ → IGc μ (fun x => κ x * (bn x ^ q : ℝ)) →
  (∀ y (s : ℂ) (B : ℝ), 1 ≤ B → HasEntriesBoundedBy B y → a ≤ s.re → s.re ≤ b → ‖E y 1 s‖ ≤ C * B ^ q) →
  ∀ s₂ : ℂ, a + 1 ≤ s₂.re → s₂.re ≤ b - 1 → AnalyticAt ℂ (fun s => GeneralLinearIntegral μ fun g => κ g * E (yg r y₀ g) 1 s) s₂

end GeneralLinearForms.ArchimedeanParameters
