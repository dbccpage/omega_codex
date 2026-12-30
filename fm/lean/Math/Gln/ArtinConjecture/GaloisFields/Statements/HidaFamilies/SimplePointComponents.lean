import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPoints
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)
set_option genInjectivity false
set_option genSizeOf false
variable {B : Base} {D : Datum B} {c : Coef B}

def SimplePointUniqueComponent : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses → ∀ (b : Bse D c) (L : Type)
  [Field L] [CharZero L] (y : b.X C →+* L), C.Simple D.β (b.pt C y) → ∀ Q ∈ minimalPrimes (b.X C), Q ≤ RingHom.ker y →
  Function.Injective ((Ideal.Quotient.mk Q).comp (algebraMap b.A (b.X C))) →
  (∀ Q' ∈ minimalPrimes (b.X C), Q' ≤ RingHom.ker y → Q' = Q) ∧ IsLocalRing (b.X C ⧸ Q) ∧ Module.Finite b.A (b.X C ⧸ Q) ∧
  ∀ g ∈ Gal D.kF, GalK D g → InvAt g (b.pt C y) → ∀ t t', ActRel g t t' →
    Ideal.Quotient.mk Q (Ideal.Quotient.mk _ (b.incl t')) = Ideal.Quotient.mk Q (Ideal.Quotient.mk _ (b.incl t))
def SimplePointUniqueComponentImplication : Prop := OccurringPointsClosed → SimplePointLifting → SimplePointEtaleOverBase → SimplePointUniqueComponent
def SimplePointLimitEigensystem : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses →
  ∀ (χ : Arith D) (f : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p), IsOfFinOrder χ.μ →
  (∀ᶠ n in NatHyperfilter₂, EvS χ n ((f n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) ∧ C.OccursInDegree D.β ((f n).comp (prT D c n))) → ∃ y, IsLim y f
def LimitEigensystemImplication : Prop := CoefficientRingProperties → WeightRingProperties → SimplePointLimitEigensystem
end ArtinGalois.Fam
