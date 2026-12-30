import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Majorants
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.UnipotentConvergence
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.PrincipalSeries

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

open GeneralLinearForms.JacquetFunctionals

section
variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}
def tl (β X : List CharacterEntry) : List CharacterEntry := X.flatMap fun x => β.map (· + x)
def xr (r : ℕ) (X : List CharacterEntry) (a : Fin r) : CharacterEntry := X.getD (r - 1 - a.val) 0
def du (b : Tri r → 𝕜) (a : Fin r) : 𝕜ˣ := if h : b (dgT a) = 0 then 1 else Units.mk0 _ h
def UnfoldedZetaIntegrand (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (X : List CharacterEntry) (f : GL (Fin r) 𝕜 → ℂ) (p : GL (Fin r) 𝕜 × (Tri r → 𝕜)) : ℂ :=
  f (wl r * p.1) * W (up hr (ArchimedeanWhittakerIntegrals.lw p.2) * up hr p.1) * ∏ a : Fin r, ch (xr r X a) (du p.2 a) * (md (p.2 (dgT a)) ^ (-((n : ℝ) - 1) / 2 - 1) : ℝ)
def UnfoldedIntegrandRight (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (X : List CharacterEntry) (f : GL (Fin r) 𝕜 → ℂ) (p : (GL (Fin r) 𝕜 × (Tri r → 𝕜)) × (Fin r → Fin (n - r - 1) → 𝕜)) : ℂ :=
  f (wl r * p.1.1) * W (sg n ^ r * hY (ArchimedeanWhittakerIntegrals.lw p.1.2) p.2 * up hr p.1.1) * ∏ a : Fin r, ch (xr r X a) (du p.1.2 a) * (md (p.1.2 (dgT a)) ^ (-((n : ℝ) - 1) / 2 - 1) : ℝ)
variable [MeasurableSpace 𝕜] (μ : Measure 𝕜)
def cvF : List (𝕜ˣ → ℂ) → 𝕜ˣ → ℂ
  | [] => fun _ => 0
  | [k] => k
  | k :: k' :: ks => cvU μ k (cvF (k' :: ks))
def WeakRankinSelbergIdentity₂ (ν : Measure (GL (Fin r) 𝕜)) (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (kL kR : 𝕜ˣ → ℂ) (e : ℂ) : Prop := ∀ a : 𝕜ˣ,
  UnipotentQuotientIntegral₄ μ ν (fun h => archZetaIntegrand hr W W' 0 h * kL (a * dt h)) = e * UnipotentQuotientIntegral₄ μ ν fun h => archDualZetaIntegrand μ W W' 0 h * kR (eps 𝕜 n ^ r * a * dt h)
end

def KernelProductIntegralMerge : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (r : ℕ) (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (α : Measure X) (β : Measure Y) [SFinite α] [SFinite β] (U : X → ℂ) (V : Y → ℂ)
  (l : Fin (r + 1) → X → 𝕜ˣ) (l' : Fin (r + 1) → Y → 𝕜ˣ) (κ κ' : Fin (r + 1) → 𝕜ˣ → ℂ) (σ₁ σ₂ ε : ℝ), 0 < ε → (∀ i, Measurable (l i) ∧ Measurable (l' i) ∧ IsRapidDecayAtZeroAndInfinity (κ i) ∧ IsRapidDecayAtZeroAndInfinity (κ' i)) →
  (∀ σ : Fin (r + 1) → ℝ, (∀ i, |σ i - σ₁| < ε) → Integrable (fun x => U x * ∏ i, (md (l i x).val ^ σ i : ℝ)) α) →
  (∀ σ : Fin (r + 1) → ℝ, (∀ i, |σ i - σ₂| < ε) → Integrable (fun y => V y * ∏ i, (md (l' i y).val ^ σ i : ℝ)) β) →
  (∀ a : Fin (r + 1) → 𝕜ˣ, ∫ x, U x * ∏ i, κ i (a i * l i x) ∂α = ∫ y, V y * ∏ i, κ' i (a i * l' i y) ∂β) →
  ∀ a : 𝕜ˣ, ∫ x, U x * cvF μ (List.ofFn κ) (a * ∏ i, l i x) ∂α = ∫ y, V y * cvF μ (List.ofFn κ') (a * ∏ i, l' i y) ∂β
def TwistedKernelConvolution : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (r : ℕ) (β : List CharacterEntry) (x : Fin (r + 1) → CharacterEntry) (k : Fin (r + 1) → 𝕜ˣ → ℂ), (∀ i, IsRapidDecayAtZeroAndInfinity (k i)) → IsRapidDecayAtZeroAndInfinity (cvF μ (List.ofFn k)) ∧
  cvF μ (List.ofFn fun i t => leftListKernel μ (x i).1 (fun u => k i u * ch (x i) u) β t / ch (x i) t) = leftListKernel μ 0 (cvF μ (List.ofFn k)) (tl β (List.ofFn x)) ∧
  cvF μ (List.ofFn fun i t => rightListKernel μ (x i).1 (fun u => k i u * ch (x i) u) β t / ch (x i) t) = rightListKernel μ 0 (cvF μ (List.ofFn k)) (tl β (List.ofFn x))
def UnipotentAbsIntegralTransform : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n : ℕ) (L : List CharacterEntry), ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, ∀ (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (g : GL (Fin n) 𝕜), Uni y →
  ∫⁻ z, ‖f (wl n * nN z * (y * dg t * g))‖ₑ ∂(Measure.pi fun _ => μ) =
    ENNReal.ofReal (∏ i : Fin n, md (t i).val ^ ((L.getD (n - 1 - i.val) 0).2.re + ((n : ℝ) - 1) / 2 - i.val)) * ∫⁻ z, ‖f (wl n * nN z * g)‖ₑ ∂(Measure.pi fun _ => μ)
def LowerIwasawaMeasureFormula : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (r : ℕ) (ν : Measure (GL (Fin r) 𝕜)), NuK ν → ∃ c : ℝ, 0 < c ∧
  (ν.prod ((Measure.pi fun _ : Tri r => μ).withDensity fun b => ENNReal.ofReal (∏ a : Fin r, md (b (dgT a)) ^ (-(a.val : ℝ) - 1)))).map (fun p : GL (Fin r) 𝕜 × (Tri r → 𝕜) => ArchimedeanWhittakerIntegrals.lw p.2 * p.1) = ENNReal.ofReal c • mG μ r
def PrincipalSeriesLowerTriangularValues : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (r : ℕ) (X : List CharacterEntry), ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r) X, ∀ (b : Tri r → 𝕜) (o : GL (Fin r) 𝕜), (∀ a, b (dgT a) ≠ 0) →
  f (wl r * (ArchimedeanWhittakerIntegrals.lw b * o)) = (∏ a : Fin r, ch (xr r X a) (du b a) * mp (b (dgT a)) ((a.val : ℂ) - ((r : ℂ) - 1) / 2)) * f (wl r * o) ∧ dt (ArchimedeanWhittakerIntegrals.lw b) = ∏ a, du b a
def St_eqv : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n r : ℕ) (hr : r < n) (W : GL (Fin n) 𝕜 → ℂ), (∀ y g : GL (Fin n) 𝕜, Uni y → W (y * g) = ek (1 * sup 0 y) * W g) →
  (∀ (h o : GL (Fin r) 𝕜) Y, hY (n := n) (h * o) Y = hY h Y * up hr.le o) ∧ ∀ (y h : GL (Fin r) 𝕜) (g : GL (Fin n) 𝕜), Uni y →
    ∫ Y, W (sg n ^ r * hY (y * h) Y * g) ∂muM μ r (n - r - 1) = ek (1 * sup 0 y) * ∫ Y, W (sg n ^ r * hY h Y * g) ∂muM μ r (n - r - 1) ∧
    ∫⁻ Y, ‖W (sg n ^ r * hY (y * h) Y * g)‖ₑ ∂muM μ r (n - r - 1) = ∫⁻ Y, ‖W (sg n ^ r * hY h Y * g)‖ₑ ∂muM μ r (n - r - 1)
def WhittakerUnfolding₂ : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (r : ℕ) (ν : Measure (GL (Fin r) 𝕜)), NuK ν → ∃ c : ℝ, 0 < c ∧ ∀ (X : List CharacterEntry) (A κ : GL (Fin r) 𝕜 → ℂ), X.length = r → X.Pairwise (fun x y => y.2.re < x.2.re) →
  (∀ y h : GL (Fin r) 𝕜, Uni y → A (y * h) = ek (1 * sup 0 y) * A h ∧ κ (y * h) = κ h) → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r) X, IGc μ (fun h => A h * f (wl r * h) * κ h) →
    INi μ ν (fun h => A h * Wf μ (-1) X f h * κ h) ∧ UnipotentQuotientIntegral₄ μ ν (fun h => A h * Wf μ (-1) X f h * κ h) = c * GeneralLinearIntegral μ fun h => A h * f (wl r * h) * κ h

end GeneralLinearForms.ArchimedeanRankinSelberg
