import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Frames
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Defs

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane Filter Topology Matrix

noncomputable section

namespace ConstantClassModuloVectorDataAtEveryPrime
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel.ConstantClassModuloVectorData
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorDataAtEveryPrime p h R)

def Frame (n : ℕ) (F' : Subfield D.K) (CE : ℝ) (e : Fin D.m → Fin R → IteratedPowerSeries D.K)
    (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))) : Prop :=
  (∀ i, D.IsHorizontalCycle₂ n F' (e i) ∧ (fun q => restrictYZero (wg D.cu (e i) q)) ∈ D.Kx) ∧
  LinearIndependent D.K (fun i => fun q => restrictYZero (wg D.cu (e i) q)) ∧ IsUnit g.det ∧
  (∀ i k, bP D.Bm (e i) (e k) = PowerSeries.X * PowerSeries.C (g i k : PowerSeries D.K)) ∧
  ∀ q0 : Fin (R * R), ∃ μ : Fin D.m → IteratedPowerSeries D.K, (∀ k, D.A n ⊤ (μ k)) ∧
      (∀ i, -PowerSeries.X * wg D.cu (e i) q0 = bP D.Bm (e i) (∑ k, μ k • e k)) ∧
      ∀ q, D.sp n (wg D.cu (∑ k, μ k • e k) q) ≤ CE * (p : ℝ) ^ n

def Tri (n : ℕ) (C : ℝ) (e : Fin D.m → Fin R → IteratedPowerSeries D.K) (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n)))
    (V : Matrix (Fin D.m) (Fin D.m) (IteratedPowerSeries D.K)) (u : IteratedPowerSeries D.K) : Prop :=
  (∀ i k, D.IsConvergentOverSubfield n (V i k)) ∧ D.IsConvergentOverSubfield n u ∧ u ≠ 0 ∧ V.det ≠ 0 ∧
  (∀ k q T f, D.IsLevelDecomposition₂ n D.F (∑ i, V i k * wg D.cu (e i) q) T f → IsSeparatedModRadius p D.β (D.r n) T →
    ∀ a ∈ T, D.ga n (f a) ≤ C * D.ga n u) ∧
  ∀ G : Matrix (Fin D.m) (Fin D.m) (IteratedPowerSeries D.K),
    G = Vᵀ * g.map (fun f => (PowerSeries.C (f : PowerSeries D.K) : IteratedPowerSeries D.K)) * V.map io2 →
    ∀ i k, D.ga n (G.adjugate i k) * D.ga n u ^ 2 ≤ C * (p : ℝ) ^ n * D.ga n G.det

end ConstantClassModuloVectorDataAtEveryPrime
variable (p : ℕ) [Fact p.Prime]

def twistedCocycleJetTrivialAtEveryPrime : Prop := ∀ (h R : ℕ) (D : ConstantClassModuloVectorDataAtEveryPrime p h R) (m : ℕ) (e : Fin m → Fin R → IteratedPowerSeries D.K)
    (c : D.Γ → Matrix (Fin m) (Fin m) (PowerSeries D.K)), (∀ i, IsPlaneEigenvectorModulo D.T D.cu 0 (e i) ∧ D.d (e i) = 0) →
    LinearIndependent D.K (fun i => fun q => restrictYZero (wg D.cu (e i) q)) →
    (∀ σ i, wg D.cu ((kC (D.ck σ)⁻¹ * ex 0 (D.lg1 σ) : IteratedPowerSeries D.K) • (D.U σ *ᵥ fun r => D.a2 σ (e i r)) -
      ∑ l, (PowerSeries.C (c σ l i) : IteratedPowerSeries D.K) • e l) = 0) →
    ∀ k : ℕ, ∃ (H : Subgroup D.Γ) (g : Matrix (Fin m) (Fin m) (PowerSeries D.K)), H.FiniteIndex ∧
      (k = 1 → H = ⊤) ∧ (g.map (PowerSeries.constantCoeff (R := D.K))).det ≠ 0 ∧ ∀ σ ∈ H, ∀ i l, ∀ j < k,
        PowerSeries.coeff j
          ((c σ * g.map (PowerSeries.map (MulSemiringAction.toRingHom D.Γ D.K σ)) - g) i l) = 0

def horizontalCyclesFree₂AtEveryPrime : Prop := ∀ (h R : ℕ) (D : ConstantClassModuloVectorDataAtEveryPrime p h R), ∃ (CE : ℝ) (n0 : ℕ), ∀ n, n0 ≤ n →
    ∃ (e : Fin D.m → Fin R → IteratedPowerSeries D.K) (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))),
      D.Frame n ⊤ CE e g ∧ ∀ w, D.IsHorizontalCycle₂ n ⊤ w → ∃ f : Fin D.m → TT D.K (D.ρ n),
        wg D.cu (w - ∑ i, (PowerSeries.C (f i : PowerSeries D.K) : IteratedPowerSeries D.K) • e i) = 0

def invariantFrameExists₂AtEveryPrime : Prop := ∀ (h R : ℕ) (D : ConstantClassModuloVectorDataAtEveryPrime p h R), ∃ (CE : ℝ) (n0 : ℕ), ∀ n, n0 ≤ n →
    ∃ (e : Fin D.m → Fin R → IteratedPowerSeries D.K) (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))),
      D.Frame n D.F CE e g ∧ ∀ σ i, wg D.cu (D.star σ (e i) - e i) = 0

def frameNormAndGramInverseAtEveryPrime : Prop := ∀ (h R : ℕ) (D : ConstantClassModuloVectorDataAtEveryPrime p h R) (CE : ℝ), ∃ (C : ℝ) (n0 : ℕ), ∀ n, n0 ≤ n →
    ∀ (e : Fin D.m → Fin R → IteratedPowerSeries D.K) (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))),
      D.Frame n D.F CE e g → (∀ σ i, wg D.cu (D.star σ (e i) - e i) = 0) → ∃ V u, D.Tri n C e g V u

def originBoundsWeightOnePartAtEveryPrime : Prop := ∀ (h R : ℕ) (D : ConstantClassModuloVectorDataAtEveryPrime p h R) (C CE : ℝ), ∃ (C' : ℝ) (n0 : ℕ), ∀ n, n0 ≤ n →
    ∀ (e : Fin D.m → Fin R → IteratedPowerSeries D.K) (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))) V u,
      D.Frame n D.F CE e g → D.Tri n C e g V u →
      ∀ (Y : Matrix (Fin D.m) (Fin R) D.K) (g0 : Matrix (Fin D.m) (Fin D.m) D.K),
      (∀ i r, Y i r = ∑ r', co (D.T r r') 0 0 * co (e i r') 0 0) →
      (∀ i k, g0 i k = PowerSeries.constantCoeff (g i k : PowerSeries D.K)) →
      (∀ r r', ‖(Yᵀ * g0⁻¹ * Y) r r'‖ * (p : ℝ) ^ n ≤ C') ∧
      ∀ (r0 : Fin R) (v : Fin (R * R) → PowerSeries D.K),
        (∀ q, v q = ∑ k, PowerSeries.C ((Yᵀ * g0⁻¹) r0 k) * restrictYZero (wg D.cu (e k) q)) →
        (∀ q, ∃ v', IsHolomorphicOverRadius D.β (D.r n) v' ∧ v q = PowerSeries.X * v') → (∀ q, PowerSeries.coeff 1 (v q) = 0) →
        ∀ q, ‖PowerSeries.coeff 2 (v q)‖ * (p : ℝ) ^ n ≤ C'

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
