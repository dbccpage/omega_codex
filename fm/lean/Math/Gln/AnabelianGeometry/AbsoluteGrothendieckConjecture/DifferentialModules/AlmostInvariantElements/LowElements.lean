import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.ConvergentSeries

set_option autoImplicit false

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent
noncomputable section

section
variable {p : ℕ} {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  {μ0 : ℝ} {m k r : ℕ}

def inv_Z (S : Con p CC μ0 m k r) (j : Fin (m + 1)) (t : ℕ) : PS m CC :=
  S.toGrp.P^[t] (MvPowerSeries.X j)

def inv_gens {S : Con p CC μ0 m k r} (W : Tw0 S) (n1 : ℕ) (z : Ix m) : Set (W.fd z).Ψ :=
  Set.range (algebraMap CC (W.fd z).Ψ) ∪
    {y | ∃ j, ¬ dead z.a j ∧ y = (W.pl z).ev (ik (inv_Z S j (z.n - n1)))}

def inv_Low {S : Con p CC μ0 m k r} (W : Tw0 S) (a : Fin m → ℕ) (n1 N : ℕ) (z : Ix m) (y : (W.fd z).Ψ) : Prop :=
  n1 ≤ z.n ∧ (∀ i, z.a i = a i ∨ z.a i = ⊤) ∧ ‖y‖ ≤ 1 ∧
    ∃ g ∈ Subfield.closure (inv_gens W n1 z), ‖y ^ N - g‖ ≤ (p : ℝ)⁻¹

def almostInvariantFromLevel (S : Con p CC μ0 m k r) (H : Set S.G) (ε : ℝ) (e : ℕ) (a : Fin m → ℕ) (n1 : ℕ) : Prop :=
  ∀ (t : ℕ) (κ : CC) (x y : PS m CC), κ ≠ 0 → x ∈ S.Dg → y ∈ S.Dg → y ≠ 0 →
    S.nm (n1 + t) (fin a) x ≤ ‖κ‖ * S.nm (n1 + t) (fin a) y →
    (∀ σ ∈ H, S.nm (n1 + t) (fin a) (S.τ σ x * y - x * S.τ σ y) ≤ ε * ‖κ‖ * S.nm (n1 + t) (fin a) y ^ 2) →
    ∃ x0 y0 : PS m CC, ConvergesOnOpenPolydisc₃ x0 ∧ ConvergesOnOpenPolydisc₃ y0 ∧ y0 ≠ 0 ∧
      S.nm (n1 + t) (fin a) (x ^ p ^ e * S.P^[t] y0 - MvPowerSeries.C (κ ^ p ^ e) * y ^ p ^ e * S.P^[t] x0) ≤
        (p : ℝ)⁻¹ * (‖κ‖ * S.nm (n1 + t) (fin a) y) ^ p ^ e * S.nm n1 (fin a) y0
end

variable (p : ℕ) (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  (μ0 : ℝ) (m k r : ℕ)

def almostInvariantAreLow : Prop := ∀ (S : Con p CC μ0 m k r) (W : Tw1 S) (H : Set S.G) (ε : ℝ) (e : ℕ) (a : Fin m → ℕ)
    (n1 : ℕ), ‖(p : CC)‖ = (p : ℝ)⁻¹ → 0 < ε → ε < 1 → (∀ i, a i ≤ n1) → almostInvariantFromLevel S H ε e a n1 →
    ∀ z : Ix m, (∀ i, z.a i = a i) → n1 ≤ z.n → ∀ (κ : CC) (f : (W.Φ z).Ψ), κ ≠ 0 → ‖f‖ ≤ ‖κ‖ →
      (∀ σ ∈ H, ‖W.τΦ z σ f - f‖ ≤ ε * ‖κ‖) → inv_Low W.toTw0 a n1 (p ^ e) z (κ⁻¹ • W.j z f)

end
end AbsoluteGrothendieck.DifferentialModuleFamily
