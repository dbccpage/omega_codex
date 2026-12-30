import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.Defs
import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.Gauss
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.PlaceReductionStatement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Model
open IsLocalRing Module Forms
open AbsoluteGrothendieck.CurvePicardCorrespondences (Cv)
open AbsoluteGrothendieck.ReductionOfPlaces (ReductionValuationRing)
open scoped IntermediateField

def ConstantExtensionStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) [Algebra (PadicAlgCl p) X.Ω]
    (L : IntermediateField (PadicAlgCl p) X.Ω) [Algebra (RatFunc (PadicAlgCl p)) L]
    [FiniteDimensional (RatFunc (PadicAlgCl p)) L] [IsScalarTower (PadicAlgCl p) (RatFunc (PadicAlgCl p)) L]
    (v : ValuationSubring X.F) (t : v) (abs : AbsoluteValue X.Ω ℝ) (g : ℕ),
    (∀ a : X.Ω, IsAlgebraic X.k a ↔ ∃ c, algebraMap (PadicAlgCl p) X.Ω c = a) →
    (∀ f, f ∈ L ↔ f ∈ X.geometric) → IsGaussNorm p abs (algebraMap X.F X.Ω t.1) →
    (∀ a, a ∈ v ↔ abs (algebraMap X.F X.Ω a) ≤ 1) → g ≤ residueGenus v →
    FiniteDimensional X.k⟮t.1⟯ X.F →
    finrank X.k⟮t.1⟯ X.F ≤ finrank (primeClosure (ResidueField v))⟮residue v t⟯ (ResidueField v) →
    ∃ (κ : Type) (_ : Field κ) (_ : IsAlgClosed κ) (_ : CharP κ p) (C : Cv κ)
      (R : ReductionValuationRing ({ F := L } : Cv (PadicAlgCl p)) C) (s : R.O) (g' : ℕ),
      (∀ a : L, a ∈ R.O ↔ abs a ≤ 1) ∧ s.1.1 = algebraMap X.F X.Ω t.1 ∧ R.KeepsDegree s ∧ g ≤ g' ∧
        AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.IsRiemannGenus κ C.F g'

def ChartsStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Ω κ : Type) [Field Ω] [Algebra (PadicAlgCl p) Ω] [Field κ] [IsAlgClosed κ]
    [CharP κ p] (L : IntermediateField (PadicAlgCl p) Ω) [Algebra (RatFunc (PadicAlgCl p)) L]
    [FiniteDimensional (RatFunc (PadicAlgCl p)) L] [IsScalarTower (PadicAlgCl p) (RatFunc (PadicAlgCl p)) L]
    (C : Cv κ) (R : ReductionValuationRing ({ F := L } : Cv (PadicAlgCl p)) C) (s : R.O) (abs : AbsoluteValue Ω ℝ)
    (D : Derivation (PadicAlgCl p) Ω Ω), Algebra.IsAlgebraic L Ω → (∀ a : L, a ∈ R.O ↔ abs a ≤ 1) →
    IsGaussNorm p abs s.1.1 → D s.1.1 = 1 → R.Good → R.KeepsDegree s → (∀ h, h ^ p ≠ R.r s) →
    ProPGrothendieck.CurveTowers.G.Gd abs D L s.1.1

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Model
