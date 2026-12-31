import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.UnipotentFolding

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

def dualZetaUnipotentIntegrand {𝕜 : Type} [RCLike 𝕜] {n r : ℕ} (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (s : ℂ) (Y : Fin r → Fin (n - r - 1) → 𝕜) (x : GL (Fin r) 𝕜) : ℂ :=
  W (sg n ^ r * hY x Y) * W' x * mp x.val.det (s - ((n : ℂ) - r) / 2)

def WTd {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (c : 𝕜) (r : ℕ) (B : ℕ → ℝ) (M : ℕ → ℕ) (W : GL (Fin n) 𝕜 → ℂ) : Prop := Continuous W ∧ (∀ y g : GL (Fin n) 𝕜, Uni y → W (y * g) = ek (c * sup 0 y) * W g) ∧
  ∀ (g : GL (Fin n) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → HasGaugeBound r (fun N => B N * C ^ M N) fun x => W (x * g)

def BlockMatrixCyclicConjugation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n r : ℕ), r < n → ∀ (h : GL (Fin r) 𝕜) (Y : Fin r → Fin (n - r - 1) → 𝕜) (a b : Fin n),
  (sg n ^ r * hY h Y * (sg n ^ r)⁻¹).val a b = if ha : n - r ≤ a.val then
      (if hb : n - r ≤ b.val then h.val ⟨a.val - (n - r), by omega⟩ ⟨b.val - (n - r), by omega⟩ else if hc : 0 < b.val then Y ⟨a.val - (n - r), by omega⟩ ⟨b.val - 1, by omega⟩ else 0)
    else if a = b then 1 else 0
def IwasawaMaximalMinorBound : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (X y o : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (j : ℕ) (e : {a : Fin n // j ≤ a.val} → Fin n), Uni y → IsUnitaryGL o → X = y * dg t * o →
  ‖(X.val.submatrix Subtype.val e).det‖ ≤ n.factorial * ∏ l : {a : Fin n // j ≤ a.val}, ‖(t l.1).val‖
def IwasawaBlockEntryBound : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n r : ℕ), r < n → ∃ K : ℕ, ∀ (t : Fin r → 𝕜ˣ) (Y : Fin r → Fin (n - r - 1) → 𝕜) (y o : GL (Fin n) 𝕜) (τ : Fin n → 𝕜ˣ) (ρ : ℝ),
  Uni y → IsUnitaryGL o → sg n ^ r * hY (dg t) Y * (sg n ^ r)⁻¹ = y * dg τ * o → 1 ≤ ρ → (∀ i j : Fin n, i.val + 1 = j.val → ‖(τ i).val‖ ≤ ρ * ‖(τ j).val‖) →
  (∀ i : Fin r, i.val = 0 → ‖(t i).val‖⁻¹ ≤ K * ρ ^ K) ∧ (∀ i j : Fin r, i.val + 1 = j.val → ‖(t i).val‖ ≤ K * ρ ^ K * ‖(t j).val‖) ∧ (∀ a k, ‖Y a k‖ ≤ K * ρ ^ K * ‖(t a).val‖) ∧
  hgt τ ≤ K * (hgt t * (1 + ‖Y‖)) ^ K
def WhittakerBlockPolynomialBound : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n r : ℕ), r < n → ∀ (r₀ : ℕ) (B₀ : ℕ → ℝ) (M₀ : ℕ → ℕ), ∃ c : ℕ, ∀ N : ℕ, ∃ (C : ℝ) (M : ℕ), ∀ W : GL (Fin n) 𝕜 → ℂ, WTd 1 r₀ B₀ M₀ W → ∀ (t : Fin r → 𝕜ˣ) (Y : Fin r → Fin (n - r - 1) → 𝕜)
  (o : GL (Fin r) 𝕜) (g : GL (Fin n) 𝕜) (B : ℝ), IsUnitaryGL o → 1 ≤ B → HasEntriesBoundedBy B g →
  ‖W (sg n ^ r * hY (dg t * o) Y * g)‖ * ((∏ i : Fin r, (1 + if i.val = 0 then ‖(t i).val‖⁻¹ else 0) * (1 + if i.val + 1 < r then ‖(rt t i).val‖ else 0)) * (1 + ‖fun a k => (t a).val⁻¹ * Y a k‖)) ^ N ≤
    C * B ^ M * (hgt t * (1 + ‖fun a k => (t a).val⁻¹ * Y a k‖)) ^ c
def St_tor : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (r : ℕ) (c : ℝ), ∃ N : ℕ, ∀ e : Fin r → ℝ, (∀ i, 0 < e i ∧ e i ≤ c) →
  Integrable (fun t : Fin r → 𝕜 => ∏ i, md (t i) ^ (e i - 1) * ((1 + ‖t i‖) ^ N)⁻¹) (Measure.pi fun _ => μ)
def ZetaMajorantFarRight : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n r : ℕ) (hr : r < n) (ν : Measure (GL (Fin r) 𝕜)), NuK ν → ∀ (r₀ r₁ : ℕ) (B₀ B₁ : ℕ → ℝ) (M₀ M₁ : ℕ → ℕ),
  ∃ σ : ℝ, ∀ R a b : ℝ, σ < a → ∃ (G : GL (Fin r) 𝕜 × (Fin r → 𝕜) → ℝ) (M : ℕ), Integrable G (ν.prod (Measure.pi fun _ => μ)) ∧
    ∀ (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ), WTd 1 r₀ B₀ M₀ W → WTd (-1) r₁ B₁ M₁ W' →
    ∀ y z (B : ℝ) (s : ℂ), 1 ≤ B → HasEntriesBoundedBy B y → HasEntriesBoundedBy R z → a ≤ s.re → s.re ≤ b → ∀ p, IsUnitaryGL p.1 → ‖inI (archZetaIntegrand hr.le (fun g => W (g * y)) (fun g => W' (g * z)) s) p.1 p.2‖ ≤ B ^ M * G p
def DualZetaMajorantFarLeft : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n r : ℕ) (_ : r < n) (ν : Measure (GL (Fin r) 𝕜)), NuK ν → ∀ (r₀ r₁ : ℕ) (B₀ B₁ : ℕ → ℝ) (M₀ M₁ : ℕ → ℕ),
  ∃ σ : ℝ, ∀ R a b : ℝ, b < -σ → ∃ (G : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (n - r - 1) → 𝕜) → ℝ) (M : ℕ),
    Integrable G ((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1))) ∧
    ∀ (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ), WTd 1 r₀ B₀ M₀ W → WTd (-1) r₁ B₁ M₁ W' →
    ∀ y z (B : ℝ) (s : ℂ), 1 ≤ B → HasEntriesBoundedBy B y → HasEntriesBoundedBy R z → a ≤ s.re → s.re ≤ b → ∀ p, IsUnitaryGL p.1.1 → ‖inI (dualZetaUnipotentIntegrand (fun g => W (g * y)) (fun g => W' (g * z)) s p.2) p.1.1 p.1.2‖ ≤ B ^ M * G p

end GeneralLinearForms.ArchimedeanRankinSelberg
