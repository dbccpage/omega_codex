import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Defs

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane Filter Topology Matrix

noncomputable section

namespace PDcAtEveryPrime
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd.PDc
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PDcAtEveryPrime p h R)

def ca : Fin h → ℤ_[p] := D.D2.choose

def Frame (n _n' : ℕ) (F' : Subfield D.K) (CE : ℝ) (e : Fin D.m → Fin R → IteratedPowerSeries D.K)
    (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))) : Prop :=
  (∀ i, D.IsHorizontalCycle n F' (e i) ∧ (fun r => restrictYZero (e i r)) ∈ D.Kx) ∧
  LinearIndependent D.K (fun i => fun r => restrictYZero (e i r)) ∧ IsUnit g.det ∧
  (∀ i k, bP D.Bm (e i) (e k) = PowerSeries.X * PowerSeries.C (g i k : PowerSeries D.K)) ∧
  ∀ (kk : ℕ) (r0 : Fin R), ∃ μ : Fin D.m → IteratedPowerSeries D.K, (∀ k, D.A n ⊤ (μ k)) ∧
      (∀ i, -PowerSeries.X * (PowerSeries.X * (D.br ((p : ℤ_[p]) ^ kk • D.ca) - 1) * e i r0) =
        bP D.Bm (e i) (∑ k, μ k • e k)) ∧
      ∀ r, D.sp n ((∑ k, μ k • e k) r) ≤ CE * (p : ℝ) ^ n * (p : ℝ) ^ n

def Tri (n : ℕ) (C : ℝ) (e : Fin D.m → Fin R → IteratedPowerSeries D.K) (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n)))
    (V : Matrix (Fin D.m) (Fin D.m) (IteratedPowerSeries D.K)) (q : IteratedPowerSeries D.K) : Prop :=
  (∀ i k, D.IsConvergentOverSubfield n (V i k)) ∧ D.IsConvergentOverSubfield n q ∧ q ≠ 0 ∧ V.det ≠ 0 ∧
  (∀ k r T u, D.IsLevelDecomposition₂ n D.F (∑ i, V i k * e i r) T u → IsSeparatedModRadius p D.β (D.r n) T → ∀ a ∈ T, D.ga n (u a) ≤ C * D.ga n q) ∧
  ∀ G : Matrix (Fin D.m) (Fin D.m) (IteratedPowerSeries D.K),
    G = Vᵀ * g.map (fun f => (PowerSeries.C (f : PowerSeries D.K) : IteratedPowerSeries D.K)) * V.map io2 →
    ∀ i k, D.ga n (G.adjugate i k) * D.ga n q ^ 2 ≤ C * (p : ℝ) ^ n * D.ga n G.det

end PDcAtEveryPrime
variable (p : ℕ) [Fact p.Prime]

def FormalSolutionCocycleTrivialModPowAtEveryPrime : Prop := ∀ (h R : ℕ) (D : PDcAtEveryPrime p h R) (m : ℕ) (e : Fin m → Fin R → IteratedPowerSeries D.K)
    (c : D.Γ → Matrix (Fin m) (Fin m) (PowerSeries D.K)), (∀ i, ThP D.T (e i) = e i) →
    LinearIndependent D.K (fun i => fun r => restrictYZero (e i r)) →
    (∀ σ i, (kC (D.ck σ)⁻¹ : IteratedPowerSeries D.K) • (D.U σ *ᵥ fun r => D.a2 σ (e i r)) =
      ∑ l, (PowerSeries.C (c σ l i) : IteratedPowerSeries D.K) • e l) →
    ∀ k : ℕ, ∃ (H : Subgroup D.Γ) (g : Matrix (Fin m) (Fin m) (PowerSeries D.K)), H.FiniteIndex ∧
      (k = 1 → H = ⊤) ∧ (g.map (PowerSeries.constantCoeff (R := D.K))).det ≠ 0 ∧ ∀ σ ∈ H, ∀ i l, ∀ j < k,
        PowerSeries.coeff j
          ((c σ * g.map (PowerSeries.map (MulSemiringAction.toRingHom D.Γ D.K σ)) - g) i l) = 0

def horizontalCyclesFreeAtEveryPrime : Prop := ∀ (h R : ℕ) (D : PDcAtEveryPrime p h R), ∃ (CE : ℝ) (n0 : ℕ), ∀ n, n0 ≤ n →
    ∃ (e : Fin D.m → Fin R → IteratedPowerSeries D.K) (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))),
      D.Frame n n ⊤ CE e g ∧ ∀ w, D.IsHorizontalCycle n ⊤ w → ∃ f : Fin D.m → TT D.K (D.ρ n),
        w = ∑ i, (PowerSeries.C (f i : PowerSeries D.K) : IteratedPowerSeries D.K) • e i

def invariantFrameExistsAtEveryPrime : Prop := ∀ (h R : ℕ) (D : PDcAtEveryPrime p h R), ∃ (CE : ℝ) (n0 : ℕ), ∀ n, n0 ≤ n →
    ∃ (n' : ℕ) (e : Fin D.m → Fin R → IteratedPowerSeries D.K) (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))),
      D.Frame n n' D.F CE e g ∧ ∀ σ i, D.star σ (e i) = e i

def frameNormAndGramInverseBoundAtEveryPrime : Prop := ∀ (h R : ℕ) (D : PDcAtEveryPrime p h R) (CE : ℝ), ∃ (C : ℝ) (n0 : ℕ), ∀ n, n0 ≤ n →
    ∀ (n' : ℕ) (e : Fin D.m → Fin R → IteratedPowerSeries D.K) (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))),
      D.Frame n n' D.F CE e g → (∀ σ i, D.star σ (e i) = e i) → ∃ V q, D.Tri n C e g V q

def originAndTorsionPointBoundsAtEveryPrime : Prop := ∀ (h R : ℕ) (D : PDcAtEveryPrime p h R) (CE C : ℝ) (ψ : AddChar (Fin h → ℤ_[p]) D.K), Tors D.β ψ →
    ∃ (C' : ℝ) (n0 : ℕ), ∀ n, n0 ≤ n → ∀ (n' : ℕ)
    (e : Fin D.m → Fin R → IteratedPowerSeries D.K) (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))) V q,
      D.Frame n n' D.F CE e g → D.Tri n C e g V q →
      ∀ (Y : Matrix (Fin D.m) (Fin R) D.K) (g0 : Matrix (Fin D.m) (Fin D.m) D.K),
      (∀ i r, Y i r = co (e i r) 0 0) → (∀ i k, g0 i k = PowerSeries.constantCoeff (g i k : PowerSeries D.K)) →
      (∀ r r', ‖(Yᵀ * g0⁻¹ * Y) r r'‖ * (p : ℝ) ^ n ≤ C') ∧
      ∀ (r0 : Fin R) (v : Fin R → PowerSeries D.K) (c : D.K),
        (∀ r, v r = ∑ k, PowerSeries.C ((Yᵀ * g0⁻¹) r0 k) * restrictYZero (e k r)) → (∀ r, Hol D.β (v r)) →
        (∀ k r, ∃ v', IsHolomorphicOverRadius D.β (D.r n) v' ∧ restrictYZero (D.cu k) * v r - v k * restrictYZero (D.cu r) = PowerSeries.X * v') →
        (∀ r, val D.β ψ (v r) = c * val D.β ψ (restrictYZero (D.cu r))) →
        ∀ k r, ‖val D.β ψ (restrictYZero (D.cu k)) * (val D.β ψ (PowerSeries.derivative (R := D.K) (v r)) - D.x * val D.β ψ (v r) -
          c * val D.β ψ (PowerSeries.derivative (R := D.K) (restrictYZero (D.cu r))))‖ * (p : ℝ) ^ n ≤ C'

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
