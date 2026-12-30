import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.LevelCoefficients

noncomputable section
namespace PadicSections
namespace G
namespace Kal
def UniqueBoundedSeries : Prop := ∀ (l : ℕ) [Fact l.Prime], (∀ (f : Tor l ℤ_[l] → Kb l) F F', Ser f F → Ser f F' → F = F') ∧
  (∀ (L : IntermediateField ℚ_[l] (Kb l)), FiniteDimensional ℚ_[l] L → ∀ c : ℝ, 0 ≤ c → ∀ f : Tor l ℤ_[l] → Kb l, Bd L c f →
    ∃ F, Ser f F ∧ ∀ n, PowerSeries.coeff n F ∈ L ∧ ‖PowerSeries.coeff n F‖ ≤ c) ∧
  ∀ (T T' : Type) [AddCommGroup T] [AddCommGroup T'] (φ : T →+ T') (ψ : Tor l T) (f : Tor l T → Kb l),
    (∀ s (e : T' →+ ℤ_[l]), cf (f ∘ pb φ ψ) s e = cf f (pb φ ψ s) (e.comp φ)) ∧
    ∀ (L : IntermediateField ℚ_[l] (Kb l)) (c : ℝ), Bd L c f → (∀ a, ψ.1 a ∈ L) → Bd L c (f ∘ pb φ ψ)
def MatchesDivisibleDivisorsReduction : Prop := BoundedFunctionsClosedAddMul → AdditiveGroupProposition → UniqueBoundedSeries → ConditionAtPrimeL
end Kal
end G
end PadicSections
