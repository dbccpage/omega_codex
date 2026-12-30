import Gln.AnabelianGeometry.SectionConjecture.Statement.FunctionFields

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection
open SectionsAndComplements.FunctionField₂ IsLocalRing

def residueGenus {L : Type} [Field L] (v : ValuationSubring L) : Cardinal :=
  genus (algebraicClosure (⊥ : Subfield (ResidueField v)) (ResidueField v)) (ResidueField v)

def HasGoodReduction (p : ℕ) [Fact p.Prime] (k F : Type) [Field k] [Algebra ℚ_[p] k] [Field F]
    [Algebra k F] : Prop :=
  ∃ v : ValuationSubring F, (∀ a : ℚ_[p], algebraMap k F (algebraMap ℚ_[p] k a) ∈ v ↔ ‖a‖ ≤ 1) ∧
    genus k F ≤ residueGenus v

def GoodReductionForm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k F : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [Field F] [Algebra k F],
    5 ≤ p → IsCurve k F → 2 ≤ genus k F → HasGoodReduction p k F → Fixes k F

end MainClauses.AnabelianReciprocity.PadicSection
