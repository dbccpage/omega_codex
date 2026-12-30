import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Unfolding

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

open GeneralLinearForms.JacquetFunctionals

def cT (β : List CharacterEntry) {r : ℕ} (v : Fin r → ℂ) : List ℂ := (List.finRange r).flatMap fun i => β.map fun _ => v i
def zs (L : List CharacterEntry) (c : List ℂ) (z : ℂ) : List CharacterEntry := List.zipWith (fun x w => (x.1, x.2 + z * w)) L c

def TensorListIdentities : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n r : ℕ) (β X : List CharacterEntry) (v : Fin r → ℂ) (z : ℂ), X.length = r → tl β (auxiliaryItem₄ X (z • v)) = zs (tl β X) (cT β v) z ∧ (cT β v).length = (tl β X).length ∧
  ((tl β X : List CharacterEntry) : Multiset CharacterEntry) = entrySums β X ∧ (tl β (List.ofFn (xr r X))).Perm (tl β X) ∧ characterSignPow 𝕜 n (auxiliaryItem₄ X (z • v)) = characterSignPow 𝕜 n X ∧ (∏ a, ch (xr r X a) (eps 𝕜 n)) = characterSignPow 𝕜 n X
def PrincipalSeriesTriangularBound : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (r : ℕ) (ν : Measure (GL (Fin r) 𝕜)), NuK ν → ∀ X : List CharacterEntry, X.length = r → X.Pairwise (fun x y => y.2.re < x.2.re) → ∃ C : ℝ, ∀ F ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r) X, ∀ B : ℝ,
  (∀ o, IsUnitaryGL o → ‖F o‖ ≤ B) → ∀ A : GL (Fin r) 𝕜 → ℝ≥0∞, Measurable A → (∀ y h : GL (Fin r) 𝕜, Uni y → A (y * h) = A h) →
  ∫⁻ p : GL (Fin r) 𝕜 × (Tri r → 𝕜), ‖F (wl r * (ArchimedeanWhittakerIntegrals.lw p.2 * p.1))‖ₑ * A (ArchimedeanWhittakerIntegrals.lw p.2 * p.1) * ENNReal.ofReal (∏ a : Fin r, md (p.2 (dgT a)) ^ (-(a.val : ℝ) - 1)) ∂ν.prod (Measure.pi fun _ => μ) ≤
    ENNReal.ofReal (C * B) * ∫⁻ o, ∫⁻ t : Fin r → 𝕜, A (gm (of.symm (diagonal t)) * o) * ENNReal.ofReal (∏ i : Fin r, md (t i) ^ ((X.getD (r - 1 - i.val) 0).2.re + i.val - ((r : ℝ) + 1) / 2)) ∂(Measure.pi fun _ => μ) ∂ν
def LeftTriangularIntegrandBound : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n r : ℕ) (hr : r < n) (ν : Measure (GL (Fin r) 𝕜)), NuK ν → ∀ (X : List CharacterEntry) (W : GL (Fin n) 𝕜 → ℂ), X.length = r → X.Pairwise (fun x y => y.2.re < x.2.re) → IsWhittakerTypeWithGauges 1 W → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r) X,
  ∃ σ₀ ε : ℝ, 0 < ε ∧ ∀ σ : Fin r → ℝ, (∀ a, σ₀ < σ a) → (∀ a b, |σ a - σ b| < ε) → Integrable (fun p => UnfoldedZetaIntegrand hr.le W X f p * ∏ a, (md (p.2 (dgT a)) ^ σ a : ℝ)) (ν.prod (Measure.pi fun _ => μ))
def RightTriangularIntegrandBound : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n r : ℕ) (hr : r < n) (ν : Measure (GL (Fin r) 𝕜)), NuK ν → ∀ (X : List CharacterEntry) (W : GL (Fin n) 𝕜 → ℂ), X.length = r → X.Pairwise (fun x y => y.2.re < x.2.re) → IsWhittakerTypeWithGauges 1 W → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r) X,
  ∃ σ₀ ε : ℝ, 0 < ε ∧ ∀ σ : Fin r → ℝ, (∀ a, σ a < -σ₀) → (∀ a b, |σ a - σ b| < ε) →
    Integrable (fun p => UnfoldedIntegrandRight hr.le W X f p * ∏ a, (md (p.1.2 (dgT a)) ^ σ a : ℝ)) ((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1)))
def ZetaIntegralsUnfoldedAtZero : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n r : ℕ) (hr : r < n) (ν : Measure (GL (Fin r) 𝕜)), NuK ν → ∃ c : ℂ, c ≠ 0 ∧ ∀ (X : List CharacterEntry) (W : GL (Fin n) 𝕜 → ℂ) (κ : 𝕜ˣ → ℂ), X.length = r → X.Pairwise (fun x y => y.2.re < x.2.re) → IsWhittakerTypeWithGauges 1 W → Continuous κ → (∀ w t : 𝕜ˣ, ‖w.val‖ = 1 → κ (w * t) = κ t) →
  ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r) X, (Integrable (fun p => UnfoldedZetaIntegrand hr.le W X f p * κ (∏ a, du p.2 a)) (ν.prod (Measure.pi fun _ => μ)) →
      UnipotentQuotientIntegral₄ μ ν (fun h => archZetaIntegrand hr.le W (Wf μ (-1) X f) 0 h * κ (dt h)) = c * ∫ p, UnfoldedZetaIntegrand hr.le W X f p * κ (∏ a, du p.2 a) ∂ν.prod (Measure.pi fun _ => μ)) ∧
    (Integrable (fun p => UnfoldedIntegrandRight hr.le W X f p * κ (∏ a, du p.1.2 a)) ((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1))) →
      UnipotentQuotientIntegral₄ μ ν (fun h => archDualZetaIntegrand μ W (Wf μ (-1) X f) 0 h * κ (dt h)) = c * ∫ p, UnfoldedIntegrandRight hr.le W X f p * κ (∏ a, du p.1.2 a) ∂(ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1)))
def WeakRankinSelbergForDecreasing : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n r : ℕ) (hr : r < n) (ν : Measure (GL (Fin r) 𝕜)), NuK ν → ∀ (β X : List CharacterEntry) (W : GL (Fin n) 𝕜 → ℂ), β.length = n → X.length = r → IsWhittakerTypeWithGauges 1 W → GG μ (MonoidHom.id _) β W → 0 < r → X.Pairwise (fun x y => y.2.re < x.2.re) → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r) X, ∀ k : Fin r → 𝕜ˣ → ℂ, (∀ i, IsRapidDecayAtZeroAndInfinity (k i)) →
  WeakRankinSelbergIdentity₂ μ ν hr.le W (Wf μ (-1) X f) (leftListKernel μ 0 (cvF μ (List.ofFn k)) (tl β X)) (rightListKernel μ 0 (cvF μ (List.ofFn k)) (tl β X)) (characterSignPow 𝕜 n X)
def ShiftedKernelsEntire : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (i : ℤ) (k₀ : 𝕜ˣ → ℂ) (L : List CharacterEntry) (c : List ℂ), IsRapidDecayAtZeroAndInfinity k₀ → c.length = L.length →
  (∀ t, Differentiable ℂ (fun z => leftListKernel μ i k₀ (zs L c z) t) ∧ Differentiable ℂ fun z => rightListKernel μ i k₀ (zs L c z) t) ∧
  ∀ R σ : ℝ, ∃ C, ∀ z : ℂ, ‖z‖ ≤ R → ∀ t : 𝕜ˣ, ‖leftListKernel μ i k₀ (zs L c z) t‖ ≤ C * md t.val ^ σ ∧ ‖rightListKernel μ i k₀ (zs L c z) t‖ ≤ C * md t.val ^ σ
def WeakIdentityLeftSideInFamily : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n r : ℕ) (hr : r < n) (ν : Measure (GL (Fin r) 𝕜)), NuK ν → ∀ (β X : List CharacterEntry) (W : GL (Fin n) 𝕜 → ℂ) (v : Fin r → ℂ) (F : ℂ → GL (Fin r) 𝕜 → ℂ) (k₀ : 𝕜ˣ → ℂ) (a : 𝕜ˣ),
  X.length = r → IsWhittakerTypeWithGauges 1 W → HS F → (∀ z, F z ∈ NormalisedPrincipalSeries (auxiliaryItem₄ X (z • v))) → IsRapidDecayAtZeroAndInfinity k₀ →
  Differentiable ℂ fun z => UnipotentQuotientIntegral₄ μ ν fun h => archZetaIntegrand hr.le W (Wf μ (-1) (auxiliaryItem₄ X (z • v)) (F z)) 0 h * leftListKernel μ 0 k₀ (tl β (auxiliaryItem₄ X (z • v))) (a * dt h)
def WeakIdentityRightSideInFamily : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n r : ℕ) (_ : r < n) (ν : Measure (GL (Fin r) 𝕜)), NuK ν → ∀ (β X : List CharacterEntry) (W : GL (Fin n) 𝕜 → ℂ) (v : Fin r → ℂ) (F : ℂ → GL (Fin r) 𝕜 → ℂ) (k₀ : 𝕜ˣ → ℂ) (a : 𝕜ˣ),
  X.length = r → IsWhittakerTypeWithGauges 1 W → HS F → (∀ z, F z ∈ NormalisedPrincipalSeries (auxiliaryItem₄ X (z • v))) → IsRapidDecayAtZeroAndInfinity k₀ →
  Differentiable ℂ fun z => UnipotentQuotientIntegral₄ μ ν fun h => archDualZetaIntegrand μ W (Wf μ (-1) (auxiliaryItem₄ X (z • v)) (F z)) 0 h * rightListKernel μ 0 k₀ (tl β (auxiliaryItem₄ X (z • v))) (a * dt h)
def WeakRankinSelbergIdentity : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n r : ℕ) (hr : r < n) (ν : Measure (GL (Fin r) 𝕜)), NuK ν → ∀ (β X : List CharacterEntry) (W : GL (Fin n) 𝕜 → ℂ), β.length = n → X.length = r → IsWhittakerTypeWithGauges 1 W → GG μ (MonoidHom.id _) β W → 0 < r → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r) X, ∀ k : Fin r → 𝕜ˣ → ℂ, (∀ i, IsRapidDecayAtZeroAndInfinity (k i)) →
  WeakRankinSelbergIdentity₂ μ ν hr.le W (Wf μ (-1) X f) (leftListKernel μ 0 (cvF μ (List.ofFn k)) (tl β X)) (rightListKernel μ 0 (cvF μ (List.ofFn k)) (tl β X)) (characterSignPow 𝕜 n X)

end GeneralLinearForms.ArchimedeanRankinSelberg
