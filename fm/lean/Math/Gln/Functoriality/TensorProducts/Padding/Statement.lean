import Gln.Functoriality.TensorProducts.Statements.IntermediateStatements
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Z
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
section defs
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
def hM (g : G 𝕜 n) : ℝ := 1 + ∑ i, ∑ j, ‖g.val i j‖ + ∑ i, ∑ j, ‖g⁻¹.val i j‖
def PsiM (h : m ≤ n) (s : ℂ) (W : G 𝕜 n → ℂ) (w : G 𝕜 m → ℂ) : ℂ :=
  ∫ t, W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t) * w t * ab (dt t) (s - ((n : ℂ) - m) / 2) ∂νS 𝕜 m
def SM' (h : m ≤ n) (σ : ℝ) (W : G 𝕜 n → ℂ) (w : G 𝕜 m → ℂ) : ℝ≥0∞ :=
  ∫⁻ t, ‖W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t) * w t * ab (dt t) (σ - ((n : ℂ) - m) / 2)‖ₑ ∂νS 𝕜 m
def characterPadding (C : CF 𝕜) (q : ℕ → C.I × ℂ) (w : G 𝕜 m → ℂ) (Φ : ∀ j, (Fin j → Fin (j + 1) → 𝕜) → ℂ) : ∀ d, G 𝕜 (m + d) → ℂ
  | 0 => w
  | d + 1 => God false (C.ch (q d).1 (q d).2) (characterPadding C q w Φ d) (Φ (m + d))
end defs
def GT2 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜],
  (∀ (n : ℕ) β N, 0 ≤ β → ∃ (C : ℝ) (r : ℕ), ∀ g x : G 𝕜 n, gg β N (g * x) ≤ C * hM x ^ r * gg β N g) ∧
  ∀ (m n : ℕ) (h : m < n) (β β' σ : ℝ), 0 ≤ β → 0 ≤ β' → β + β' < σ → ∃ N,
    Integrable (fun t : G 𝕜 m => gg β N (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t) * gg β' 0 t * ‖dt t‖ ^ (dk 𝕜 * (σ - ((n : ℝ) - m) / 2))) (νS 𝕜 m)
def PaddingTheorem : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (C : CF 𝕜) (m d : ℕ), ∃ γ > (0 : ℝ), ∀ (α α' η : ℝ) (q : ℕ → C.I × ℂ)
  (W : G 𝕜 (m + d + 1) → ℂ) (w : G 𝕜 m → ℂ) (Φ : Tw 𝕜), 0 ≤ α → 0 ≤ α' → 0 < η →
  α' + γ * η < (q 0).2.re → (∀ j, (q j).2.re + γ * η < (q (j + 1)).2.re) → WhittakerWithSharpGauge true α W → WhittakerWithSharpGauge false α' w →
  DifferentiableOn ℂ (fun s => AdjacentRankRankinSelbergIntegral s W (characterPadding C q w (fun j => Φ j) d)) {s | α + α' < s.re} ∧
  ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) (X : Y → G 𝕜 (m + d + 1)) (κ : Y → ℂ) (D H : Y → ℝ) (ρ' : ℝ), SFinite ν ∧
    Measurable X ∧ Measurable κ ∧ Measurable D ∧ Measurable H ∧ 0 ≤ ρ' ∧
    ρ' ≤ γ * (1 + α + α' + η + ∑ j ∈ Finset.range d, ‖(q j).2‖) ∧ (∀ y, 0 < D y ∧ 1 ≤ H y ∧ hM (X y) ≤ H y) ∧
    (∀ s : ℂ, α + α' < s.re → s.re ≤ α + α' + η → AdjacentRankRankinSelbergIntegral s W (characterPadding C q w (fun j => Φ j) d) =
      ∫ y, κ y * (D y : ℂ) ^ s * PsiM (by omega) s (rt (X y) W) w ∂ν) ∧
    ∀ σ σ' : ℝ, α + α' < σ → σ ≤ α + α' + η → |σ' - (α + α')| ≤ η →
      ∫⁻ y, ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * SM' (by omega) σ (rt (X y) W) w ∂ν < ∞ ∧
      Integrable (fun y => ‖κ y‖ * D y ^ σ' * H y ^ (-ρ')) ν
open RankinSelbergTheory in
def GlobalIntegralTranslates : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (n m : ℕ) (h : m < n) (a : Cusp k (Fin n)) (π : Cusp k (Fin m))
  (f : ℂ → ℂ) (α α' : ℝ) (W : RP k → LocalHarmonicAnalysis.Lr.G ℝ n → ℂ) (W' : CP k → LocalHarmonicAnalysis.Lr.G ℂ n → ℂ) (w : RP k → LocalHarmonicAnalysis.Lr.G ℝ m → ℂ) (w' : CP k → LocalHarmonicAnalysis.Lr.G ℂ m → ℂ),
  0 < m → a.Unitary → π.Unitary → CyclicBaseChange.IsFinitePartLFunction a π f → 0 ≤ α → 0 ≤ α' →
  (∀ v, ArchimedeanWhittakerTheory.GodementSections.WhittakerWithSharpGauge true α (W v) ∧ ArchimedeanWhittakerTheory.GodementSections.WhittakerWithSharpGauge false α' (w v)) → (∀ v, ArchimedeanWhittakerTheory.GodementSections.WhittakerWithSharpGauge true α (W' v) ∧ ArchimedeanWhittakerTheory.GodementSections.WhittakerWithSharpGauge false α' (w' v)) →
  Fac true a (archimedeanPureTensor W W') → Fac false π (archimedeanPureTensor w w') →
  ∃ (I : ArchimedeanGL₃ k n → ℂ → ℂ) (c : ℂ), c ≠ 0 ∧ (∀ s, Measurable (I · s)) ∧
    (∀ R : ℝ, ∃ (C : ℝ) (r : ℕ), ∀ x (s : ℂ), ‖s‖ ≤ R → ‖I x s‖ ≤ C * ((∏ v, hM (x.1 v)) * ∏ v, hM (x.2 v)) ^ r) ∧
    ∀ x, Differentiable ℂ (I x) ∧ ∀ s : ℂ, α + α' < s.re →
      I x s = c * f s * ((∏ v, PsiM h.le s (rt (x.1 v) (W v)) (w v)) * ∏ v, PsiM h.le s (rt (x.2 v) (W' v)) (w' v))
end FontaineMazurTheory.Z
