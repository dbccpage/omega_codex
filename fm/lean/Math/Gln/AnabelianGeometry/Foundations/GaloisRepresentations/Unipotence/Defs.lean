import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WithLevel.Conclusion

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

def PlacesOverConjugate : Prop :=
  ∀ (K : Type) [Field K] (w w' : ValuationSubring (HE.Cl K)), HE.below w = HE.below w' →
    ∃ g : HE.GK K, HE.act g w = w'

def ResidueFieldCardOverPlace : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (x : B.HPlace ka K) (w : ValuationSubring (HE.Cl K)), HE.below w = x.1 →
    FunctionFieldLFunctionRoots.qw w = Nat.card ka ^ x.deg

def TameInertiaRelation : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E),
    (∀ i j, Continuous fun g => (W g : Matrix (Fin 2) (Fin 2) E) i j) →
    (∀ g i j, FunctionFieldLFunctionRoots.InPowMulIntegralClosure l 3 ((W g : Matrix (Fin 2) (Fin 2) E) i j - (1 : Matrix (Fin 2) (Fin 2) E) i j)) →
  ∀ (x : B.HPlace ka K) (w : ValuationSubring (HE.Cl K)), HE.below w = x.1 →
  ∀ F : HE.GK K, HE.FrobAt F w → ∀ i : HE.GK K, HE.InertAt i w →
    W (F * i * F⁻¹) = W i ^ FunctionFieldLFunctionRoots.qw w

def UnipotentOfConjPow : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    (q : ℕ), 2 ≤ q → ∀ A B : Matrix.GeneralLinearGroup (Fin 2) E,
    Matrix.det (A : Matrix (Fin 2) (Fin 2) E) = 1 →
    (∀ i j, FunctionFieldLFunctionRoots.InPowMulIntegralClosure l 3 ((A : Matrix (Fin 2) (Fin 2) E) i j - (1 : Matrix (Fin 2) (Fin 2) E) i j)) →
    B * A * B⁻¹ = A ^ q → ((A : Matrix (Fin 2) (Fin 2) E) - 1) ^ 2 = 0

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
