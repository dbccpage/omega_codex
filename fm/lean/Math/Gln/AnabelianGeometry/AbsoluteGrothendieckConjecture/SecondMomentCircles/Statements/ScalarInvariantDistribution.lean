import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def L3core_Cut : Prop :=
  ∀ (μ : Dist p (Lat p (Fin 3))) (B : ℝ) (N' N : ℕ) (u : Fin 3 → ℤ_[p]),
    2 ≤ N' → N' ≤ N → HasOrderTwoGrowth p μ → FT p μ B → Rat p μ →
    (∀ b : ℤ_[p], ‖b - 1‖ ≤ InvPrimePow₂ p N → Inv p μ (fun x => b • x)) →
    Inv p μ (fun x i => u i * x i) → (∀ i, ‖u i - 1‖ ≤ InvPrimePow₂ p N) → Function.Injective u →
    ∀ f, IsInd p f (cell p N' (fun _ => 1)) → μ f = 0

def FourierBoundedOnCharacters {ι : Type} [Fintype ι] (μ : Dist p (Lat p ι)) (B : ℝ) : Prop :=
  ∀ e : ℚ_[p] → ℂ_[p], IsAddCharWithIntegerKernel p e → ∀ (n : ℕ) (δ : ι → ZMod (p ^ n))
    (χ : LocallyConstant (Lat p ι) ℂ_[p]),
    (∀ x, χ x = e ((∑ i, (((δ i).val : ℕ) : ℚ_[p]) * ((x i : ℤ_[p]) : ℚ_[p])) / (p : ℚ_[p]) ^ n)) →
    ‖μ χ‖ ≤ B

def L3coreE_Cut : Prop :=
  ∀ (μ : Dist p (Lat p (Fin 3))) (B : ℝ) (N' N : ℕ) (u : Fin 3 → ℤ_[p]),
    2 ≤ N' → N' ≤ N → HasOrderTwoGrowth p μ → FourierBoundedOnCharacters p μ B → Rat p μ →
    (∀ b : ℤ_[p], ‖b - 1‖ ≤ InvPrimePow₂ p N → Inv p μ (fun x => b • x)) →
    Inv p μ (fun x i => u i * x i) → (∀ i, ‖u i - 1‖ ≤ InvPrimePow₂ p N) → Function.Injective u →
    ∀ f, IsInd p f (cell p N' (fun _ => 1)) → μ f = 0

end
end AbsoluteGrothendieck.SecondMomentDistributions
