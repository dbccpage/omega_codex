import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part15

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter IntermediateField ProPGrothendieck.CurveTowers Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
theorem towersLiveOnInertia_of_ramificationSpreads (hH : RamificationSpreads) (hB : UnramifiedTowersVanish) : TowersLiveOnInertia := by
  intro p _ X ζ O τ hζ hτ w y t e ξ hG hL ht hN hex
  have h1 : ∃ (w₁ : AbsoluteValue X.T.KK ℝ) (y₁ : X.T.KK) (k : ℕ) (d : O.toSubgroup), LiesOverDiscBoundary p w₁ y₁ ∧ d.1 ∈ X.TowerInertiaSet w₁ ∧ τ d = 1 ∧
      ¬ (p : ℤ_[p]) ∣ e k d := by
    by_contra hc
    obtain ⟨k, d, hd, hnd⟩ := hex
    exact hnd (hB p X ζ O τ hζ hτ w y t e ξ hG hL ht hN (fun w' y' k d hG' hd' hτd => by
      by_contra h
      exact hc ⟨w', y', k, d, hG', hd', hτd, h⟩) k d hd)
  obtain ⟨w₁, y₁, k, d, hG1, hd1, hd2, hd3⟩ := h1
  exact hH p X ζ O τ hζ hτ w₁ w y₁ y t e ξ hG1 hG hL ht hN ⟨k, d, hd1, hd2, hd3⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
