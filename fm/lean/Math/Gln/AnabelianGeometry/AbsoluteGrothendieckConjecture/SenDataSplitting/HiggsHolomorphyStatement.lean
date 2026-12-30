import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.JetStatements

namespace AbsoluteGrothendieck.W71
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def HiggsComponentsHolomorphic : Prop := ∀ (g h : ℕ) (G : GaussField₂ p g) (β : (Fin h → ℤ_[p]) → G.CC) (x : G.CC)
    (κ : G.De → Fin h → ℤ_[p]) (b : G.De → PowerSeries G.CC) (T0 : Finset G.CC),
    (∀ a, β a = ∑ i, G.io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) → (∀ a, β a ∈ G.FF) → finsetAlgebraicOver G.FF T0 →
    (∀ σ : G.De, (∀ s ∈ T0, σ.1 s = s) → σ.1 x - x = -β (κ σ)) →
    (∀ σ τ : G.De, (∀ s ∈ T0, σ.1 s = s) → (∀ s ∈ T0, τ.1 s = s) →
      b (σ * τ) = b σ + es (β (κ σ)) * PowerSeries.map (σ.1 : G.CC →+* G.CC) (b τ)) →
    (∀ (r : ℝ) (Ξ : Finset (Fin h → ℤ_[p])), 0 < r → (∃ t : G.CC, ‖t‖ = r) → (∀ a, r * ‖β a‖ ≠ expConvergenceRadius p) →
      (∀ a, ∃! ξ, ξ ∈ Ξ ∧ r * ‖β (a - ξ)‖ < expConvergenceRadius p) → ∀ ε : ℝ, 0 < ε →
      G.HoldsOnOpenGaussSubgroup fun σ => ∃ u, Rep β r (b σ) Ξ u ∧ ∀ a ∈ Ξ, ∀ n, ‖PowerSeries.coeff n (u a)‖ * r ^ n ≤ ε) →
    ∃ w : Fin g → PowerSeries G.CC, (∀ j, Hol β (w j)) ∧ ∀ n : ℕ, ∃ u : G.CC, G.HoldsOnOpenGaussSubgroup fun σ =>
      (∀ j, σ.1 (PowerSeries.coeff n (es (-x) * w j)) = PowerSeries.coeff n (es (-x) * w j)) ∧
      PowerSeries.coeff n (es (-x) * b σ) - ∑ j, PowerSeries.coeff n (es (-x) * w j) * G.zp (G.κ j σ) = σ.1 u - u

end
end AbsoluteGrothendieck.W71
