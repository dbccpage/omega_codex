import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Model
open SectionsAndComplements.FunctionField₂ IsLocalRing Module Forms
open scoped IntermediateField

structure IsGauss (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra ℚ_[p] F] (t : F)
    (v : ValuationSubring F) : Prop where
  padic : ∀ a : ℚ_[p], algebraMap ℚ_[p] F a ∈ v ↔ ‖a‖ ≤ 1
  transcendental : ∀ P : Polynomial ℤ, P.Monic → v.valuation (Polynomial.aeval t P) = 1

def PolesLE (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] (f t : F) (N : ℕ) : Prop :=
  ∀ P : ValuationSubring F, IsPlace K P → P.valuation f ≤ max 1 (P.valuation t) ^ N

def ContractionStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ_[p] F] (x : F) (v : ValuationSubring F),
    FiniteDimensional ℚ_[p]⟮x⟯ F → IsGauss p x v → ∃ t, ∀ w, IsGauss p t w ↔ w = v

def RiemannStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (t : X.F) (N : ℕ), Transcendental X.k t →
    ∃ (g n : ℕ) (f : Fin n → X.F), genus X.k X.F = g ∧ LinearIndependent X.k f ∧
      (∀ i, PolesLE X.k (f i) t N) ∧ N * finrank X.k⟮t⟯ X.F + 1 ≤ n + g

def ResidueBoundStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type) [Field R] [CharP R p] (t : R) (g : ℕ), ¬ IsIntegral ℤ t →
    FiniteDimensional (primeClosure R)⟮t⟯ R → g ≤ genus (primeClosure R) R →
    ∀ᶠ N in Filter.atTop, ∀ (e n : ℕ) (u : R) (f : Fin n → R), 0 < e → u ≠ 0 →
      LinearIndependent (primeClosure R) f → (∀ i, PolesLE (primeClosure R) (u * f i ^ e) t (e * N)) →
      n + g ≤ N * finrank (primeClosure R)⟮t⟯ R + 1

def DegreeStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) [Algebra ℚ_[p] X.F] [IsScalarTower ℚ_[p] X.k X.F]
    (v : ValuationSubring X.F) (t : v), Transcendental X.k t.1 → FiniteDimensional ℚ_[p]⟮t.1⟯ X.F →
    (∀ w, IsGauss p t.1 w ↔ w = v) → genus X.k X.F ≤ residueGenus v →
    finrank X.k⟮t.1⟯ X.F ≤ finrank (primeClosure (ResidueField v))⟮residue v t⟯ (ResidueField v)

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Model
