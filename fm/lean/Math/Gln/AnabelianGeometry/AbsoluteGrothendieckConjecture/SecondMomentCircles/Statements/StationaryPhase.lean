import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def StationaryPhaseFourierBound : Prop :=
  ∀ (e : ℚ_[p] → ℂ_[p]) (lg : ℤ_[p] → ℤ_[p]), IsAddCharWithIntegerKernel p e →
    (∀ u ∈ U2 p, ∀ v ∈ U2 p, lg (u * v) = lg u + lg v) →
    (∀ u ∈ U2 p, ‖lg u‖ = (p : ℝ) ^ 2 * ‖u - 1‖) →
    ∀ (N M : ℕ) (α : Fin 3 → ℤ_[p]) (a : Fin 3 → ℕ),
    2 ≤ N → 2 * N ≤ M → (∀ i, ‖α i‖ = InvPrimePow₂ p (a i)) → (∀ i, 2 * a i + 2 ≤ M) →
    ∀ g : Lat p (Fin 3) → ℂ_[p],
      (∀ y, g y = if ∀ i, ‖y i - 1‖ ≤ InvPrimePow₂ p N then
        e (∑ i, ((α i * lg (y i) : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ M) else 0) →
      Lev p g (M + 2) ∧
      ∀ (δ : Fin 3 → ZMod (p ^ (M + 2))) (c : ℂ_[p]),
        c = ((p : ℂ_[p]) ^ (Fintype.card (Fin 3) * (M + 2)))⁻¹ * ∑ y : Fin 3 → ZMod (p ^ (M + 2)),
          g (fun i => (((y i).val : ℕ) : ℤ_[p])) *
            e (-(∑ i, (((δ i).val : ℕ) : ℚ_[p]) * (((y i).val : ℕ) : ℚ_[p])) /
              (p : ℚ_[p]) ^ (M + 2)) →
        ‖c‖ ≤ (p : ℝ) ^ (3 * ((M + 1) / 2 + 1)) ∧
          (c ≠ 0 → ∀ i, ¬ p ^ (a i + 1) ∣ (δ i).val)

end
end AbsoluteGrothendieck.SecondMomentDistributions
