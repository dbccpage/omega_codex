import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Statement

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Prim {ι : Type} (z : Lat p ι) : Prop := ∃ i, ‖z i‖ = 1

def Eig {ι : Type} (N : Module.End ℤ_[p] (Lat p ι)) (z : Lat p ι) : Prop :=
  ∃ u : ℤ_[p], N z = u • z

def One (n : ℕ) {ι : Type} (L : Module.End ℤ_[p] (Lat p ι)) : Module.End ℤ_[p] (Lat p ι) :=
  1 + ((p : ℤ_[p]) ^ n) • L

def NonEigenvectorNeighborhoodBound : Prop :=
  (∀ (h : ℕ) (L : Module.End ℤ_[p] (Lat p (Fin h))) (z : Lat p (Fin h)),
    Prim p z → ¬ Eig p (One p 2 L) z →
    ∃ κ : ℕ, ∀ z' ∈ cell p (κ + 1) z, Prim p z' ∧ ¬ Eig p (One p 2 L) z' ∧
      ∀ j : ℕ, ¬ Eig p (One p 2 L ^ (p ^ j)) z' ∧
        ∃ Lj : Module.End ℤ_[p] (Lat p (Fin h)),
          One p 2 L ^ (p ^ j) = One p (j + 2) Lj ∧
          (∃ q : Polynomial ℤ_[p], Lj = L + (p : ℤ_[p]) • Polynomial.aeval L q) ∧
          (∀ l : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p], l z' = 0 → ‖l (Lj z')‖ ≤ (p : ℝ) ^ (-(κ : ℤ))) ∧
          ∃ l : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p], l z' = 0 ∧ ‖l (Lj z')‖ = (p : ℝ) ^ (-(κ : ℤ))) ∧
  ∀ (h : ℕ) (L : Module.End ℤ_[p] (Lat p (Fin h))),
    IsOpen {z : Lat p (Fin h) | ¬ Eig p (One p 2 L) z}

def AdaptedFormMatrix : Prop :=
  ∀ (h : ℕ) (hh : 2 ≤ h) (z w : Lat p (Fin h)) (Ω : Matrix (Fin h) (Fin h) ℤ_[p]),
    Prim p z → (Ω = 0 ∨ (3 ≤ h ∧ Ωᵀ = -Ω ∧ IsUnit Ω.det)) →
    ∃ A : Matrix (Fin h) (Fin h) ℤ_[p], IsUnit A.det ∧
      A ⟨0, by omega⟩ ⬝ᵥ z = 1 ∧ (∀ i, i ≠ ⟨0, by omega⟩ → A i ⬝ᵥ z = 0) ∧
      (∀ l : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p], l z = 0 → ‖l w‖ ≤ ‖A ⟨1, by omega⟩ ⬝ᵥ w‖) ∧
      ∀ i, i ≠ ⟨0, by omega⟩ → ∃ l' : Fin h → ℤ_[p], l' ⬝ᵥ z = 1 ∧ l' ⬝ᵥ (Ω *ᵥ A i) = 0

def CongruencePowerNormBound : Prop :=
  ∀ (h : ℕ) (L : Module.End ℤ_[p] (Lat p (Fin h))) (k t : ℕ) (x : Lat p (Fin h)) (i : Fin h),
    ‖(One p (k + 2) L ^ t) x i - x i - (t : ℤ_[p]) * (p : ℤ_[p]) ^ (k + 2) * L x i‖
      ≤ ‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-(2 * (k : ℤ) + 3))

def NonEigenvectorSetOpen : Prop :=
  ∀ (h : ℕ) (L : Module.End ℤ_[p] (Lat p (Fin h))),
    IsOpen {z : Lat p (Fin h) | ¬ ∃ j : ℕ, Eig p (One p 2 L ^ (p ^ j)) z}

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
