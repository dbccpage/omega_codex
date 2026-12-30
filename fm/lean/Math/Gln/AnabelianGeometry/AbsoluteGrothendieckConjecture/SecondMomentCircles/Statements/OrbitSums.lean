import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def FreeOrbitSumBound : Prop :=
  ∀ (G X : Type) [Group G] [Finite G] [MulAction G X] [Fintype X] (f : X → ℂ_[p]) (R : ℝ),
    0 ≤ R → (∀ (g : G) (x : X), f (g • x) = f x) → (∀ x, ‖f x‖ ≤ R) →
    (∀ x, f x ≠ 0 → MulAction.stabilizer G x = ⊥) →
    ‖∑ x, f x‖ ≤ R * ‖((Nat.card G : ℕ) : ℚ_[p])‖

def StabiliserOrbitSumBound : Prop :=
  ∀ (G X : Type) [Group G] [Finite G] [MulAction G X] [Fintype X] (f : X → ℂ_[p]) (R : ℝ)
    (e : ℕ), 0 ≤ R → (∀ (g : G) (x : X), f (g • x) = f x) → (∀ x, ‖f x‖ ≤ R) →
    (∀ x, f x ≠ 0 →
      (p : ℝ) ^ (-(e : ℤ)) ≤ ‖((Nat.card (MulAction.stabilizer G x) : ℕ) : ℚ_[p])‖) →
    ‖∑ x, f x‖ ≤ R * (p : ℝ) ^ e * ‖((Nat.card G : ℕ) : ℚ_[p])‖

def CommutingPermOrbitSumBound : Prop :=
  ∀ (X : Type) [Fintype X] (σ τ : Equiv.Perm X) (n e : ℕ) (f : X → ℂ_[p]) (R : ℝ),
    0 ≤ R → Commute σ τ → σ ^ (p ^ n) = 1 → τ ^ (p ^ n) = 1 →
    (∀ x, f (σ x) = f x) → (∀ x, f (τ x) = f x) → (∀ x, ‖f x‖ ≤ R) →
    (∀ x, f x ≠ 0 → ∀ s t : ℕ, (σ ^ s * τ ^ t) x = x → p ^ (n - e) ∣ s ∧ p ^ (n - e) ∣ t) →
    ‖∑ x, f x‖ ≤ R * (p : ℝ) ^ (2 * e) / (p : ℝ) ^ (2 * n)

def LatticeOrbitBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (b : ℤ_[p]) (N : ℕ)
    (Ψ : Lat p ι →ₗ[ℤ_[p]] Lat p ι) (l : Fin 2 → Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (u : Fin 2 → ℤ_[p])
    (κ n k₀ : ℕ) (R : ℝ) (f : LocallyConstant (Lat p ι) ℂ_[p]),
    b ∈ U2 p → ‖b - 1‖ = InvPrimePow₂ p N → (∀ x i, ‖Ψ x i - x i‖ < 1) →
    Inv p μ (fun x => b • x) → Inv p μ Ψ →
    (∀ j x, l j (Ψ x) = u j * l j x) → (∀ j, u j ∈ U2 p) → ‖u 0 - u 1‖ = InvPrimePow₂ p κ →
    Lev p f n → (∀ x, f (b • x) = f x) → (∀ x, f (Ψ x) = f x) → (∀ x, ‖f x‖ ≤ 1) →
    (∀ x, f x ≠ 0 → (∀ j, InvPrimePow₂ p k₀ ≤ ‖l j x‖) ∧ ∀ g, IsInd p g (cell p n x) → ‖μ g‖ ≤ R) →
    k₀ < n → 0 ≤ R →
    ‖μ f‖ ≤ R * (p : ℝ) ^ (2 * (k₀ + κ + N)) / (p : ℝ) ^ (2 * n)

end
end AbsoluteGrothendieck.SecondMomentDistributions
