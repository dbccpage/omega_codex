import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.InductiveIdentity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanWhittakerIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

section
variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}
def jt (t : 𝕜) (z : Fin r → 𝕜) (b' : Tri r → 𝕜) : Tri (r + 1) → 𝕜 := fun p =>
  if h0 : p.1.1.val = 0 then (if h1 : p.1.2.val = 0 then t else z ⟨p.1.2.val - 1, by have := p.1.2.isLt; omega⟩)
  else b' ⟨(⟨p.1.1.val - 1, by have := p.1.1.isLt; omega⟩, ⟨p.1.2.val - 1, by have := p.1.2.isLt; have h2 : p.1.1.val ≤ p.1.2.val := p.2; omega⟩),
    by have h2 : p.1.1.val ≤ p.1.2.val := p.2; exact Fin.mk_le_mk.2 (by omega)⟩
def zc (h : r + 1 < n) (t : 𝕜) (Y' : Fin r → Fin (n - r - 1) → 𝕜) : Fin r → 𝕜 := fun a => t * Y' a ⟨n - r - 2, by omega⟩
def yy (h : r + 1 < n) (y : Fin (n - 2 - r) → 𝕜) (Y' : Fin r → Fin (n - r - 1) → 𝕜) : Fin (r + 1) → Fin (n - (r + 1) - 1) → 𝕜 := fun a c =>
  if h0 : a.val = 0 then y ⟨c.val, by have := c.isLt; omega⟩
  else Y' ⟨a.val - 1, by have := a.isLt; omega⟩ ⟨c.val, by have := c.isLt; omega⟩ + Y' ⟨a.val - 1, by have := a.isLt; omega⟩ ⟨n - r - 2, by omega⟩ * y ⟨c.val, by have := c.isLt; omega⟩
def wg (k : 𝕜ˣ → ℂ) (a : 𝕜ˣ) (e : ℝ) (t : 𝕜) : ℂ := uk (fun u => k (a * u)) t * (md t ^ e : ℝ)
def TT (n : ℕ) (k : Fin (r + 1) → 𝕜ˣ → ℂ) (a : Fin (r + 1) → 𝕜ˣ) (b' : Tri r → 𝕜) : ℂ := ∏ i : Fin r, wg (k i.succ) (a i.succ) (-((n : ℝ) - 1) / 2 - 1) (b' (dgT i))
variable [MeasurableSpace 𝕜] (μ : Measure 𝕜)
def WhittakerKernelIdentityAt (n r : ℕ) (h : r < n) (W : GL (Fin n) 𝕜 → ℂ) : Prop := ∀ kL kR : Fin r → 𝕜ˣ → ℂ, (∀ i, IsRapidDecayAtZeroAndInfinity (kL i) ∧ IsRapidDecayAtZeroAndInfinity (kR i) ∧ FEk μ (MonoidHom.id _) (kL i) (kR i) W) → ∀ (a : Fin r → 𝕜ˣ) (g : GL (Fin n) 𝕜),
  ∫ b, L4 h.le W kL a g b ∂Measure.pi (fun _ => μ) = ∫ p, R4 W kR a g p ∂(Measure.pi fun _ => μ).prod (muM μ r (n - r - 1))
end

def St_v1 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n r : ℕ) (h : r + 1 < n) (t : 𝕜) (z : Fin r → 𝕜) (b' : Tri r → 𝕜) (y : Fin (n - 2 - r) → 𝕜) (Y' : Fin r → Fin (n - r - 1) → 𝕜), t ≠ 0 → (∀ i, b' (dgT i) ≠ 0) →
  (up h.le (lw (jt t z b')) : GL (Fin n) 𝕜) = cj r t z * ((sg n)⁻¹ * up (by omega) (lw b') * sg n) ∧
  (sg n * uj r t y * ((sg n)⁻¹ * up (by omega) (lw b') * sg n) : GL (Fin n) 𝕜) = up (by omega) (lw b') * (sg n * uj r t y) ∧
  (sg n ^ r * hY (lw b') Y' * (sg n * uj r t y) : GL (Fin n) 𝕜) = sg n ^ (r + 1) * hY (lw (jt t (zc h t Y') b')) (yy h y Y') ∧
  jt t z b' (dgT 0) = t ∧ ∀ i : Fin r, jt t z b' (dgT i.succ) = b' (dgT i)
def St_v2 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ r : ℕ,
  MeasurableEmbedding (fun p : 𝕜 × (Fin r → 𝕜) × (Tri r → 𝕜) => jt p.1 p.2.1 p.2.2) ∧
  MeasurePreserving (fun p : 𝕜 × (Fin r → 𝕜) × (Tri r → 𝕜) => jt p.1 p.2.1 p.2.2) (μ.prod ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ))) (Measure.pi fun _ => μ)
def St_v3 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n r : ℕ) (h : r < n) (c : 𝕜) (W : GL (Fin n) 𝕜 → ℂ) (k : Fin r → 𝕜ˣ → ℂ), IsWhittakerTypeWithGauges c W → (∀ i, IsRapidDecayAtZeroAndInfinity (k i)) →
  ∀ (a : Fin r → 𝕜ˣ) (g : GL (Fin n) 𝕜), Integrable (L4 h.le W k a g) (Measure.pi fun _ => μ) ∧ Integrable (R4 W k a g) ((Measure.pi fun _ => μ).prod (muM μ r (n - r - 1)))
def MixedIntegrandIntegrable : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n r : ℕ) (h : r + 1 < n) (c : 𝕜) (W : GL (Fin n) 𝕜 → ℂ) (k : Fin (r + 1) → 𝕜ˣ → ℂ) (k₀ : 𝕜ˣ → ℂ),
  IsWhittakerTypeWithGauges c W → (∀ i, IsRapidDecayAtZeroAndInfinity (k i)) → IsRapidDecayAtZeroAndInfinity k₀ → ∀ (a : Fin (r + 1) → 𝕜ˣ) (a₀ : 𝕜ˣ) (e : ℝ) (g : GL (Fin n) 𝕜),
  Integrable (fun q : (Tri r → 𝕜) × 𝕜 × (Fin (n - 2 - r) → 𝕜) => W (up (by omega) (lw q.1) * (sg n * uj r q.2.1 q.2.2 * g)) * TT n k a q.1 * wg k₀ a₀ e q.2.1)
    ((Measure.pi fun _ => μ).prod (μ.prod (Measure.pi fun _ => μ)))
def St_v4 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n r : ℕ) (h : r + 1 < n) (F : (Tri (r + 1) → 𝕜) × (Fin (r + 1) → Fin (n - (r + 1) - 1) → 𝕜) → ℂ),
  Integrable F ((Measure.pi fun _ => μ).prod (muM μ (r + 1) (n - (r + 1) - 1))) →
  Integrable (fun q : (𝕜 × (Fin (n - 2 - r) → 𝕜)) × (Tri r → 𝕜) × (Fin r → Fin (n - r - 1) → 𝕜) => F (jt q.1.1 (zc h q.1.1 q.2.2) q.2.1, yy h q.1.2 q.2.2) * (md q.1.1 ^ r : ℝ))
    ((μ.prod (Measure.pi fun _ => μ)).prod ((Measure.pi fun _ => μ).prod (muM μ r (n - r - 1)))) ∧
  ∫ q : (𝕜 × (Fin (n - 2 - r) → 𝕜)) × (Tri r → 𝕜) × (Fin r → Fin (n - r - 1) → 𝕜), F (jt q.1.1 (zc h q.1.1 q.2.2) q.2.1, yy h q.1.2 q.2.2) * (md q.1.1 ^ r : ℝ)
    ∂(μ.prod (Measure.pi fun _ => μ)).prod ((Measure.pi fun _ => μ).prod (muM μ r (n - r - 1))) = ∫ p, F p ∂(Measure.pi fun _ => μ).prod (muM μ (r + 1) (n - (r + 1) - 1))
def RankStepLeftIntegral : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n r : ℕ) (h : r + 1 < n) (c : 𝕜) (W : GL (Fin n) 𝕜 → ℂ) (k : Fin (r + 1) → 𝕜ˣ → ℂ), IsWhittakerTypeWithGauges c W → (∀ i, IsRapidDecayAtZeroAndInfinity (k i)) →
  ∀ (a : Fin (r + 1) → 𝕜ˣ) (g : GL (Fin n) 𝕜), ∫ b, L4 h.le W k a g b ∂Measure.pi (fun _ => μ) =
    ∫ b', (∫ p, L3 W (k 0) (a 0) ((sg n)⁻¹ * up (by omega) (lw b') * sg n * g) r p ∂μ.prod (Measure.pi fun _ => μ)) * TT n k a b' ∂Measure.pi fun _ => μ
def RankStepFirstIteratedIntegral : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n r : ℕ) (h : r + 1 < n) (c : 𝕜) (W : GL (Fin n) 𝕜 → ℂ) (k : Fin (r + 1) → 𝕜ˣ → ℂ) (k₀ : 𝕜ˣ → ℂ),
  IsWhittakerTypeWithGauges c W → (∀ i, IsRapidDecayAtZeroAndInfinity (k i)) → IsRapidDecayAtZeroAndInfinity k₀ → ∀ (a : Fin (r + 1) → 𝕜ˣ) (g : GL (Fin n) 𝕜),
  ∫ b', (∫ p, R3 W k₀ (a 0) ((sg n)⁻¹ * up (by omega) (lw b') * sg n * g) r p ∂μ.prod (Measure.pi fun _ => μ)) * TT n k a b' ∂(Measure.pi fun _ => μ) =
    ∫ p : 𝕜 × (Fin (n - 2 - r) → 𝕜), wg k₀ (eps 𝕜 n * a 0) (-((n : ℝ) - 1) / 2 + r - 1) p.1 *
      ∫ b', L4 (by omega) W (fun i => k i.succ) (fun i => a i.succ) (sg n * uj r p.1 p.2 * g) b' ∂(Measure.pi fun _ => μ) ∂μ.prod (Measure.pi fun _ => μ)
def RankStepSecondIteratedIntegral : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n r : ℕ) (h : r + 1 < n) (c : 𝕜) (W : GL (Fin n) 𝕜 → ℂ) (k : Fin (r + 1) → 𝕜ˣ → ℂ), IsWhittakerTypeWithGauges c W → (∀ i, IsRapidDecayAtZeroAndInfinity (k i)) →
  ∀ (a : Fin (r + 1) → 𝕜ˣ) (g : GL (Fin n) 𝕜), ∫ p : 𝕜 × (Fin (n - 2 - r) → 𝕜), wg (k 0) (eps 𝕜 n * a 0) (-((n : ℝ) - 1) / 2 + r - 1) p.1 *
      ∫ q, R4 W (fun i => k i.succ) (fun i => a i.succ) (sg n * uj r p.1 p.2 * g) q ∂((Measure.pi fun _ => μ).prod (muM μ r (n - r - 1))) ∂μ.prod (Measure.pi fun _ => μ) =
    ∫ q, R4 W k a g q ∂(Measure.pi fun _ => μ).prod (muM μ (r + 1) (n - (r + 1) - 1))
def RankInductionStep₂ : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n r : ℕ) (h : r + 1 < n) (W : GL (Fin n) 𝕜 → ℂ), IsWhittakerTypeWithGauges 1 W → WhittakerKernelIdentityAt μ n r (by omega) W → WhittakerKernelIdentityAt μ n (r + 1) h W

end GeneralLinearForms.ArchimedeanWhittakerIntegrals
