import Mathlib

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField Pointwise

variable (k F : Type) [Field k] [Field F] [Algebra k F]

structure IsCurve : Prop where
  finite : ∃ t : F, Transcendental k t ∧ FiniteDimensional k⟮t⟯ F
  const (a : F) : IsAlgebraic k a → a ∈ (algebraMap k F).range

variable {F} in
structure IsPlace (w : ValuationSubring F) : Prop where
  ne : w ≠ ⊤
  mem (a : k) : algebraMap k F a ∈ w

def regular : Submodule k Ω[F⁄k] :=
  ⨅ (w : ValuationSubring F) (_ : IsPlace k w), .span k {ω | ∃ a ∈ w, ∃ b ∈ w, ω = a • KaehlerDifferential.D k F b}

def genus : Cardinal := Module.rank k (regular k F)

variable {F} in
def Inertial {L : Type} [Field L] [Algebra F L] (w : ValuationSubring L) (σ : L ≃ₐ[F] L) : Prop :=
  (∀ x, σ x ∈ w ↔ x ∈ w) ∧ ∀ x ∈ w, σ x - x ∈ w.nonunits

def unr (S : Set (ValuationSubring F)) : IntermediateField F (AlgebraicClosure F) :=
  .fixedField (Subgroup.closure {σ | ∃ w : ValuationSubring (AlgebraicClosure F),
    IsPlace k w ∧ w.comap (algebraMap F _) ∉ S ∧ Inertial w σ})

abbrev FundamentalGroupOutside (S : Set (ValuationSubring F)) := unr k F S ≃ₐ[F] unr k F S

def Fixes : Prop :=
  ∀ (ι : AlgebraicClosure k →ₐ[k] unr k F ∅) (s : (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) →ₜ* FundamentalGroupOutside k F ∅),
    (∀ σ a, s σ (ι a) = ι (σ a)) → ∃! w : ValuationSubring (unr k F ∅), IsPlace k w ∧ ∀ σ x, s σ x ∈ w ↔ x ∈ w

def FieldForm : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F], IsCurve K F → 2 ≤ genus K F → Fixes K F

def LocalForm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k F : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Field F] [Algebra k F],
    IsCurve k F → 2 ≤ genus k F → Fixes k F

end SectionsAndComplements.FunctionField₂
