import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.HighestWeightVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.LocalStatements
open scoped NumberField Classical
open NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup
open WeilDeligneTheory (Mat Pt)
noncomputable section
namespace BaseChangeAndInduction
def TameStep : Prop := ∀ (c : ℕ) (E : Type) [Field E] [NumberField E] (w : Pl E) (D : Type) [Ring D]
  [Algebra (Ew E w) D] [FiniteDimensional (Ew E w) D] [TopologicalSpace D] [IsModuleTopology (Ew E w) D],
  1 < c → (∀ x : D, x ≠ 0 → IsUnit x) → Algebra.IsCentral (Ew E w) D → Module.finrank (Ew E w) D = c ^ 2 →
  c ∣ Ideal.absNorm w.asIdeal - 1 → ∀ (d : ℕ) (ρ : Dˣ →* Mat d ℂ), 1 < d → IsOpen {g | ρ g = 1} → WeilDeligneTheory.Irred ρ →
  ∃ (η : (Ew E w)ˣ →* ℂˣ), Continuous η ∧ (orderOf η).Prime ∧ orderOf η ∣ c ∧ ∀ (g : Dˣ) (z : (Ew E w)ˣ),
    (z : Ew E w) = reducedNorm₂ c (Ew E w) (g : D) → η z ≠ 1 → (ρ g).trace = 0
end BaseChangeAndInduction
