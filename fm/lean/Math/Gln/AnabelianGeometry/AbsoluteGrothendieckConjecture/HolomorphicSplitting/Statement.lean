import Mathlib

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting
noncomputable section

def OpenVerticalStrip (s t : ℝ) : Set ℂ := {u : ℂ | s < u.re ∧ u.re < t}
def OpenAnnulus₂ (r R : ℝ) : Set ℂ := {u : ℂ | r < ‖u‖ ∧ ‖u‖ < R}
def Out (r : ℝ) : Set ℂ := {u : ℂ | r < ‖u‖}

section
variable {E : Type} [NormedRing E] [NormedAlgebra ℂ E]
def IsBoundedHolomorphicOn (U : Set ℂ) (f : ℂ → E) : Prop := DifferentiableOn ℂ f U ∧ ∃ C : ℝ, ∀ u ∈ U, ‖f u‖ ≤ C
def GG (U : Set ℂ) (T : ℂ → E) : Prop := ∃ l : List (ℂ → E), (∀ F ∈ l, IsBoundedHolomorphicOn U F) ∧
  ∀ u ∈ U, T u = (l.map fun F : ℂ → E => NormedSpace.exp (F u)).prod
variable (E) in
def Spl (U V : Set ℂ) : Prop := ∀ f : ℂ → E, IsBoundedHolomorphicOn (U ∩ V) f →
  ∃ l r : ℂ → E, IsBoundedHolomorphicOn U l ∧ IsBoundedHolomorphicOn V r ∧ ∀ u ∈ U ∩ V, f u = l u + r u
end

def CartanOrCartierStatement : Prop := ∀ (E : Type) [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]
    (al s c c' t be : ℝ) (T : ℂ → E), al < c → s < c → c < c' → c' < t → c' < be → GG (OpenVerticalStrip s t) T →
    ∃ A B : ℂ → E, DifferentiableOn ℂ A (OpenVerticalStrip al c') ∧ (∀ u ∈ OpenVerticalStrip al c', IsUnit (A u)) ∧ GG (OpenVerticalStrip c be) B ∧
      ∀ u ∈ OpenVerticalStrip c c', A u * T u = B u
def BirkhoffFactorisationAnnulus : Prop := ∀ (E : Type) [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]
    (R0 R1 R2 R3 : ℝ) (M : ℂ → E), 0 < R0 → R0 < R1 → R1 < R2 → R2 < R3 → DifferentiableOn ℂ M (OpenAnnulus₂ R0 R3) →
    (∀ u ∈ OpenAnnulus₂ R0 R3, IsUnit (M u)) →
    ∃ (H K : ℂ → E) (k : ℕ) (C : ℝ), DifferentiableOn ℂ H (Metric.ball 0 R2) ∧ DifferentiableOn ℂ K (Out R1) ∧
      (∀ u ∈ Out R1, ‖K u‖ ≤ C * ‖u‖ ^ k) ∧ (∀ u ∈ Out R1, IsUnit (K u)) ∧
      ∀ u ∈ OpenAnnulus₂ R1 R2, IsUnit (H u) ∧ H u * M u = K u
def FactorisationProperty : Prop := ∀ (E : Type) [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] (U V : Set ℂ),
    IsOpen U → IsOpen V → Spl E U V → ∃ ε : ℝ, 0 < ε ∧ ∀ T : ℂ → E, DifferentiableOn ℂ T (U ∩ V) →
      (∀ u ∈ U ∩ V, ‖T u - 1‖ ≤ ε) → ∃ α β : ℂ → E, IsBoundedHolomorphicOn U α ∧ IsBoundedHolomorphicOn V β ∧
        ∀ u ∈ U ∩ V, T u = NormedSpace.exp (α u) * NormedSpace.exp (β u)
def AdditiveSplittingStrips : Prop := ∀ (E : Type) [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] (al c c' be : ℝ),
    al < c → c < c' → c' < be → Spl E (OpenVerticalStrip al c') (OpenVerticalStrip c be)
def EntireApproximationStrip : Prop := ∀ (E : Type) [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] (s c c' t ε : ℝ)
    (F : ℂ → E), s < c → c < c' → c' < t → 0 < ε → IsBoundedHolomorphicOn (OpenVerticalStrip s t) F →
    ∃ Q : ℂ → E, Differentiable ℂ Q ∧ ∀ u ∈ OpenVerticalStrip c c', ‖Q u - F u‖ ≤ ε
def AdditiveSplittingAnnulus : Prop := ∀ (E : Type) [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] (r R : ℝ),
    0 < r → r < R → Spl E (Metric.ball 0 R) (Out r)
def GroupProperty : Prop := ∀ (E : Type) [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] (U : Set ℂ) (T T' : ℂ → E),
    GG U T → (IsBoundedHolomorphicOn U T ∧ (∀ u ∈ U, IsUnit (T u)) ∧ GG U (fun u : ℂ => Ring.inverse (T u)) ∧
      (∀ V : Set ℂ, V ⊆ U → GG V T) ∧ (GG U T' → GG U fun u : ℂ => T u * T' u))
def FiniteOrderHasLog : Prop := ∀ (E : Type) [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] (γ : E) (e : ℕ),
    0 < e → γ ^ e = 1 → ∃ Λ : E, NormedSpace.exp Λ = γ

end
end AbsoluteGrothendieck.BanachHolomorphicSplitting
