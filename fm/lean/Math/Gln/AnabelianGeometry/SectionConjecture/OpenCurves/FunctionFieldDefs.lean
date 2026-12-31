import Gln.AnabelianGeometry.SectionConjecture.Statement.FundamentalGroups

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open Cardinal

section
variable (k F : Type) [Field k] [Field F] [Algebra k F] (S : Set (ValuationSubring F))

variable {F} in
def IsRational (v : ValuationSubring F) : Prop := ∀ x ∈ v, ∃ a : k, x - algebraMap k F a ∈ v.nonunits

def deg : Cardinal :=
  #{z : Red F (AlgebraicClosure k) // z.W ∈ S ∧ IsPlace k z.W ∧ ∀ a : k, z.Sends (algebraMap k F a) (algebraMap k _ a)}

def FixesIn (E : Type) [Field E] [Algebra F E] [Algebra k E] : Prop :=
  ∀ (ι : AlgebraicClosure k →ₐ[k] E) (s : Gal k →ₜ* (E ≃ₐ[F] E)), (∀ σ a, s σ (ι a) = ι (σ a)) →
    ∃ w : ValuationSubring E, IsRational k (w.comap (algebraMap F E)) ∧ ∀ w', (IsPlace k w' ∧ ∀ σ x, s σ x ∈ w' ↔ x ∈ w') ↔ w' = w
end

def OpenForm : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (S : Set (ValuationSubring F)), IsCurve K F →
    (2 < 2 * genus K F + deg K F S ∨ ∃ x y : geo K F (unr K F S), x * y ≠ y * x) → FixesIn K F (unr K F S)

def BirationalForm : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F], IsCurve K F → FixesIn K F (AlgebraicClosure F)

def BigCover : Prop :=
  ∀ (k F L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L]
    [IsScalarTower k F L] (S : Set (ValuationSubring F)), #k ≤ 𝔠 → IsCurve k F → IsUnr k F S L →
    (2 < 2 * genus k F + #{v : Place k F // v.1 ∈ S} ∨ ∃ x y : L ≃ₐ[F] L, x * y ≠ y * x) →
    ∃ M : IntermediateField F L, FiniteDimensional F M ∧ 2 ≤ genus k M

def Limit : Prop :=
  ∀ (K F E : Type) [Field K] [NumberField K] [Field F] [Field E] [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (S : Set (ValuationSubring F)) (ι : AlgebraicClosure K →ₐ[K] E) (s : Gal K →ₜ* (E ≃ₐ[F] E)) (L : IntermediateField F E),
    IsCurve K F → IsUnr K F S E → (∀ σ a, s σ (ι a) = ι (σ a)) → FiniteDimensional F L → (∀ σ, ∀ x ∈ L, s σ x = x) → 2 ≤ genus K L →
    ∃! w : ValuationSubring E, IsPlace K w ∧ ∀ σ x, s σ x ∈ w ↔ x ∈ w

def Split : Prop :=
  ∀ (k F E : Type) [Field k] [CharZero k] [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]
    [IsGalois F E] (ι : AlgebraicClosure k →ₐ[k] E) (w : ValuationSubring E), IsCurve k F → IsPlace k w →
    IsRational k (w.comap (algebraMap F E)) →
    ∃ s : Gal k →ₜ* (E ≃ₐ[F] E), (∀ σ a, s σ (ι a) = ι (σ a)) ∧ ∀ σ x, s σ x ∈ w ↔ x ∈ w

end SectionsAndComplements.FunctionField₂
