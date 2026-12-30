import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.TorusBoundsConcatenation
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.EntireFunction

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

open GeneralLinearForms.JacquetFunctionals

def ShiftedAlongLine (L : List (ℤ × ℂ)) (v : List ℂ) (z : ℂ) : List (ℤ × ℂ) := List.zipWith (fun x w => (x.1, x.2 + z * w)) L v
def v2 {n : ℕ} (v : List ℂ) : Fin n → ℂ := fun i => v.getD (i.val / 2) 0
def HasTorusBound {n : ℕ} (e : ℕ → ℝ) (W : GL (Fin n) ℝ → ℂ) : Prop := ∀ N : ℕ, ∃ C : ℝ, ∀ (y : GL (Fin n) ℝ) (t : Fin n → ℝˣ) (o : GL (Fin n) ℝ), Uni y → IsUnitaryGL o →
  ‖W (y * dg t * o)‖ * ∏ i : Fin n, (if i.val + 1 < n then (1 + ‖(rt t i).val‖) ^ N else 1) ≤ C * ∏ i : Fin n, md (t i).val ^ (e i.val + ((n : ℝ) - 1) / 2 - i.val)

def BlockCharacterGammaIdentity : Prop := ∀ i ε : ℤ, ∃ u : ℂ, u ≠ 0 ∧ ∀ z m s : ℂ, GaussianGammaProductRight ℝ (entrySums (pr (i, z)) {(ε, m)}) s * (Gammaℂ (s + z + (i.natAbs : ℂ) / 2 + m))⁻¹ =
  u * GaussianGammaProductLeft ℝ (entrySums (pr (i, z)) {(ε, m)}) s * (Gammaℂ (1 - s - z + (i.natAbs : ℂ) / 2 - m))⁻¹
def GammaIdentityUniformInShifts : Prop := ∀ (L : List (ℤ × ℂ)) (X : List CharacterEntry) (p : Multiset (ℤ × ℂ)), pR p = (X : Multiset CharacterEntry).map Prod.snd → p.map (fun x => (-x.1, x.2)) = p → ∃ u : ℂ, u ≠ 0 ∧
  ∀ (v : List ℂ) (z s : ℂ), v.length = L.length → GaussianGammaProductRight ℝ (entrySums (bL (ShiftedAlongLine L v z)) X) s * rg (lR (tR (ShiftedAlongLine L v z) p)) s = u * GaussianGammaProductLeft ℝ (entrySums (bL (ShiftedAlongLine L v z)) X) s * rg (lR (dualParameter (tR (ShiftedAlongLine L v z) p))) (1 - s)
def St_inv : Prop := ∀ μ : Measure ℝ, IsSelfDualMeasure μ → ∀ (r : ℕ) (ν : Measure (GL (Fin r) ℝ)), NuK ν → ∀ F : GL (Fin r) ℝ → ℂ, (INi μ ν (fun x => F (wl r * transposeInverse₃ x)) ↔ INi μ ν F) ∧ UnipotentQuotientIntegral₄ μ ν (fun x => F (wl r * transposeInverse₃ x)) = UnipotentQuotientIntegral₄ μ ν F
def NearCentreMajorantRight : Prop := ∀ μ : Measure ℝ, IsSelfDualMeasure μ → ∀ (r : ℕ) (ν : Measure (GL (Fin r) ℝ)), NuK ν → ∀ (W : GL (Fin (r + 1)) ℝ → ℂ) (W' : GL (Fin r) ℝ → ℂ) (e : ℕ → ℝ) (ε : ℝ) (A : ℕ), Continuous W → Continuous W' → HasTorusBound e W → 0 < ε → (∀ k, |e k| < ε / 4) →
  INi μ ν (fun x => (‖W' x‖ ^ 2 / (1 + ‖ArchimedeanWhittaker.lastRow₃ x‖) ^ A : ℝ) * mp x.val.det (1 - ε)) → ∀ a b : ℝ, 1 / 2 - ε / 4 < a → ∃ G : GL (Fin r) ℝ × (Fin r → ℝ) → ℝ, Integrable G (ν.prod (Measure.pi fun _ => μ)) ∧
    ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ∀ p, IsUnitaryGL p.1 → ‖inI (archZetaIntegrand r.le_succ W W' s) p.1 p.2‖ ≤ G p
def NearCentreMajorantLeft : Prop := ∀ μ : Measure ℝ, IsSelfDualMeasure μ → ∀ (r : ℕ) (ν : Measure (GL (Fin r) ℝ)), NuK ν → ∀ (W : GL (Fin (r + 1)) ℝ → ℂ) (W' : GL (Fin r) ℝ → ℂ) (e : ℕ → ℝ) (ε : ℝ) (A : ℕ), Continuous W → Continuous W' → HasTorusBound e W → 0 < ε → (∀ k, |e k| < ε / 4) →
  INi μ ν (fun x => (‖W' (wl r * transposeInverse₃ x)‖ ^ 2 / (1 + ‖ArchimedeanWhittaker.lastRow₃ x‖) ^ A : ℝ) * mp x.val.det (1 - ε)) → ∀ a b : ℝ, b < 1 / 2 + ε / 4 → ∃ G : GL (Fin r) ℝ × (Fin r → ℝ) → ℝ, Integrable G (ν.prod (Measure.pi fun _ => μ)) ∧
    ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ∀ p, IsUnitaryGL p.1 → ‖inI (archDualZetaIntegrand μ W W' s) p.1 p.2‖ ≤ G p
def St_cau : Prop := ∀ (F : ℂ → ℂ) (a b C c : ℝ), a < b → DifferentiableOn ℂ F {s | a - 1 < s.re ∧ s.re < b + 1} → (∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ C * Real.exp (c * |s.im|)) → ∀ s : ℂ, a < s.re → s.re < b →
  2 * Real.pi * F s = (∫ y : ℝ, F (b + y * I) * exp ((b + y * I - s) ^ 2) / (b + y * I - s)) - ∫ y : ℝ, F (a + y * I) * exp ((a + y * I - s) ^ 2) / (a + y * I - s)
def ReciprocalGammaGrowthInStrips : Prop := ∀ (k : ℕ) (R a b : ℝ), ∃ C c : ℝ, ∀ (P : Multiset ℂ) (s : ℂ), P.card = k → (∀ x ∈ P, ‖x‖ ≤ R) → a ≤ s.re → s.re ≤ b → ‖rg P s‖ ≤ C * Real.exp (c * |s.im|)
def GaussianCauchyIntegral (F : ℂ → ℂ) (x : ℝ) (s : ℂ) : ℂ := ∫ y : ℝ, F (x + y * I) * exp ((x + y * I - s) ^ 2) / (x + y * I - s)
def LineIntegralHolomorphicInParameter : Prop := ∀ (F : ℂ → ℂ → ℂ) (x C c R : ℝ), (∀ z ∈ Metric.ball (0 : ℂ) R, Continuous fun y : ℝ => F z (x + y * I)) → (∀ y : ℝ, DifferentiableOn ℂ (fun z => F z (x + y * I)) (Metric.ball 0 R)) →
  (∀ z ∈ Metric.ball (0 : ℂ) R, ∀ y : ℝ, ‖F z (x + y * I)‖ ≤ C * Real.exp (c * |y|)) → (∀ s : ℂ, s.re ≠ x → DifferentiableOn ℂ (fun z => GaussianCauchyIntegral (F z) x s) (Metric.ball 0 R)) ∧
  ∀ z ∈ Metric.ball (0 : ℂ) R, DifferentiableOn ℂ (GaussianCauchyIntegral (F z) x) {s | s.re ≠ x} ∧ ∀ δ > 0, ∃ C', ∀ s : ℂ, δ ≤ |s.re - x| → |s.re - x| ≤ δ⁻¹ → ‖GaussianCauchyIntegral (F z) x s‖ ≤ C' * Real.exp (c * |s.im|)
def ZetaIntegralsHolomorphicInFamily : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n r : ℕ) (hr : r < n) (ν : Measure (GL (Fin r) 𝕜)), NuK ν → ∀ (β : List CharacterEntry) (v : Fin n → ℂ) (F : ℂ → GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (R : ℝ), HS F →
  (∀ z, F z ∈ NormalisedPrincipalSeries (auxiliaryItem₄ β (z • v))) → IsWhittakerTypeWithGauges (-1) W' → ∃ σ : ℝ, (∀ s : ℂ, σ < s.re → DifferentiableOn ℂ (fun z => ze μ ν hr.le (Wf μ 1 (auxiliaryItem₄ β (z • v)) (F z)) W' s) (Metric.ball 0 R) ∧
      DifferentiableOn ℂ (fun z => zd μ ν (Wf μ 1 (auxiliaryItem₄ β (z • v)) (F z)) W' (-s)) (Metric.ball 0 R)) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) R, DifferentiableOn ℂ (ze μ ν hr.le (Wf μ 1 (auxiliaryItem₄ β (z • v)) (F z)) W') {s | σ < s.re} ∧ DifferentiableOn ℂ (zd μ ν (Wf μ 1 (auxiliaryItem₄ β (z • v)) (F z)) W') {s | s.re < -σ}) ∧
    ∀ a b : ℝ, σ < a → ∃ C, ∀ z ∈ Metric.ball (0 : ℂ) R, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖ze μ ν hr.le (Wf μ 1 (auxiliaryItem₄ β (z • v)) (F z)) W' s‖ ≤ C ∧ ‖zd μ ν (Wf μ 1 (auxiliaryItem₄ β (z • v)) (F z)) W' (-s)‖ ≤ C
def SmallExponentBlockContinuation : Prop := ∀ μ : Measure ℝ, IsSelfDualMeasure μ → ∀ (r : ℕ) (ν : Measure (GL (Fin r) ℝ)), NuK ν → ∀ (X : List CharacterEntry) (p : Multiset (ℤ × ℂ)), X.length = r → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := r) X, IsWeightedSquareIntegrable μ ν (Wf μ (-1) X f) → IsWeightedSquareIntegrable μ ν (fun g => Wf μ (-1) X f (wl r * transposeInverse₃ g)) → ∃ δ : ℝ, 0 < δ ∧
  ∀ (L : List (ℤ × ℂ)) (u : ℂ), 2 * L.length = r + 1 → (∀ x ∈ L, |x.2.re| < δ) → L.Pairwise (fun x y => y.2.re < x.2.re) →
  (∀ s, GaussianGammaProductRight ℝ (entrySums (bL L) X) s * rg (lR (tR L p)) s = u * GaussianGammaProductLeft ℝ (entrySums (bL L) X) s * rg (lR (dualParameter (tR L p))) (1 - s)) → ∀ f₀ ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := r + 1) (bL L), ∃ (E : ℂ → ℂ) (σ : ℝ), Differentiable ℂ E ∧
    (∀ a b : ℝ, ∃ C c : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖E s‖ ≤ C * Real.exp (c * |s.im|)) ∧ ∀ s : ℂ, σ < s.re → ze μ ν r.le_succ (Wf μ 1 (bL L) f₀) (Wf μ (-1) X f) s * rg (lR (tR L p)) s = E s ∧
      zd μ ν (Wf μ 1 (bL L) f₀) (Wf μ (-1) X f) (-s) * characterSignPow ℝ (r + 1) X * u * rg (lR (dualParameter (tR L p))) (1 + s) = E (-s)
def St_ub1 : Prop := ∀ μ : Measure ℝ, IsSelfDualMeasure μ → ∀ (r : ℕ) (ν : Measure (GL (Fin r) ℝ)), NuK ν → ∀ L : List (ℤ × ℂ), 2 * L.length = r + 1 → ∀ f₀ ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := r + 1) (bL L), ∀ X : List CharacterEntry, X.length = r →
  ∀ p : Multiset (ℤ × ℂ), pR p = (X : Multiset CharacterEntry).map Prod.snd → p.map (fun x => (-x.1, x.2)) = p → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := r) X, IsWeightedSquareIntegrable μ ν (Wf μ (-1) X f) → IsWeightedSquareIntegrable μ ν (fun g => Wf μ (-1) X f (wl r * transposeInverse₃ g)) →
  ∃ σ : ℝ, ∀ b : ℝ, σ < b → ∃ E : ℂ → ℂ, DifferentiableOn ℂ E {s | -b < s.re ∧ s.re < b} ∧ (∀ δ > 0, ∃ C c : ℝ, ∀ s : ℂ, -b + δ ≤ s.re → s.re ≤ b - δ → ‖E s‖ ≤ C * Real.exp (c * |s.im|)) ∧
    ∀ s : ℂ, σ < s.re → s.re < b → ze μ ν r.le_succ (Wf μ 1 (bL L) f₀) (Wf μ (-1) X f) s * rg (lR (tR L p)) s = E s ∧
      zd μ ν (Wf μ 1 (bL L) f₀) (Wf μ (-1) X f) (-s) * characterSignPow ℝ (r + 1) X * GaussianGammaProductRight ℝ (entrySums (bL L) X) (-s) * rg (lR (tR L p)) (-s) = E (-s) * GaussianGammaProductLeft ℝ (entrySums (bL L) X) (-s)

end GeneralLinearForms.ArchimedeanRankinSelberg
