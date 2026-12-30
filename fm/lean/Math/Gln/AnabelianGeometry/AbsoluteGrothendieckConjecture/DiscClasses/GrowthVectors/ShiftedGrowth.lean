import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.GrowthVectors.ShiftedOperator

namespace AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h R f : ℕ} (L : LeafModule₂ p CC m h R f) {r : Fin (m + 1) → ℝ}

theorem th_grow (hr : ∀ i, 0 ≤ r i) (hr0 : 0 < r 0) (hβ : ∀ i a b, L.β i (a + b) = L.β i a + L.β i b)
    (hw : L.w 0 = 1) {μ : ℝ} (h1 : 1 ≤ μ * r 0)
    (hC : ∀ (i : Fin m) a, ‖(L.w i.succ : CC) * L.β i.succ a‖ * r i.succ ≤ μ * r 0)
    (γ : CC) (a : Fin (m + 1) → Fin h → ℤ_[p]) :
    ∀ (k : ℕ) (v : Fin R → LeafSeriesFractionField m CC) (K : ℝ),
      (∀ j : ℕ, L.Bd r (L.pol ((Polynomial.X - Polynomial.C γ) ^ j) v) (K * μ ^ j)) →
      ∀ (B : ℕ) (g : PS m CC) (K' : ℝ), HasGaussNormLe r g K' →
      L.Bd r (L.pol ((Polynomial.X - Polynomial.C (γ + L.β 0 (a 0))) ^ k)
        (((sK m CC)⁻¹ ^ B * ik (AbsoluteGrothendieck.DiscClassDeformation.br L.β a * g)) • v)) (K' / r 0 ^ B * K * μ ^ k) := by
  intro k
  induction k with
  | zero =>
    intro v K hv B g K' hg
    have h0 := hv 0
    simp only [pow_zero, connectionPolynomial_one, mul_one] at h0 ⊢
    exact classNormLe_smul L hr expSeries_mul_expSeries hβ (localizedNormLe_inv_s_pow_mul_bracket_mul L hr0 a hg B) h0
  | succ k ih =>
    intro v K hv B g K' hg
    rw [pow_succ, connectionPolynomial_mul, th_step L hw a B g γ v, pol_add_right]
    have hv' : ∀ j : ℕ, L.Bd r (L.pol ((Polynomial.X - Polynomial.C γ) ^ j)
        (L.pol (Polynomial.X - Polynomial.C γ) v)) (K * μ * μ ^ j) := fun j => by
      rw [← connectionPolynomial_mul, ← pow_succ]
      convert hv (j + 1) using 1
      ring
    have A1 := ih _ _ hv' B g K' hg
    have A2 := ih v K hv (B + 1) _ _ (normLe_shiftedOperatorCoefficient L hr h1 hC a B hg)
    have hrB : r 0 ^ B ≠ 0 := pow_ne_zero _ hr0.ne'
    have e1 : K' / r 0 ^ B * (K * μ) * μ ^ k = K' / r 0 ^ B * K * μ ^ (k + 1) := by ring
    have e2 : μ * r 0 * K' / r 0 ^ (B + 1) * K * μ ^ k = K' / r 0 ^ B * K * μ ^ (k + 1) := by
      rw [pow_succ]; field_simp; ring
    rw [e1] at A1
    rw [e2] at A2
    have := classNormLe_add L hr A1 A2
    rwa [max_self] at this

end
end AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors
