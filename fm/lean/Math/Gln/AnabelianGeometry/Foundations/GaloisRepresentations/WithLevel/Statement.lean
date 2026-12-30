import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WithLevel.Conclusion

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open FunctionFieldLFunctionRoots

def PartialLFunctionFactorization {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    (S : Finset (B.HPlace ka K)) (g : ℤ) (K0 : B.HDiv ka K)
    (om : (B.HPlace ka K → K) →ₗ[ka] ka) (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ)
    (y : HE.GK K → EllAdicAlgClosure l) (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (A : Multiset (PadicAlgCl l)) : Prop :=
  (∀ a ∈ A, ‖a‖ = 1) ∧ (A.card : ℤ) = 2 * (cC g M ch + (fD (S \ HeckeConductorPlaces M ch)).deg) ∧
    (∀ m : ℕ, 1 ≤ m → tS pi (S ∪ HeckeConductorPlaces M ch) y ch m = -ps A m) ∧
    ‖A.prod - (epC g K0 om ψ pi M ch *
        ∏ v ∈ S \ HeckeConductorPlaces M ch, (ch (piE pi (Finsupp.single v 1)) : PadicAlgCl l)) ^ 2‖ ≤
      ‖(l : PadicAlgCl l)‖ ^ 2

def LFunctionFactorizationWithLevel : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (S : Finset (B.HPlace ka K))
    (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), NondegenerateLevelContext l p S W →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ),
    x0 ∉ M → x0 ∉ S → x0.deg = 1 → IsHecke M ch → TrivAt x0 ch →
    ∃ A : Multiset (PadicAlgCl l), PartialLFunctionFactorization S g K0 om ψ pi (y0 j W 1) M ch A

def InverseCharacterRootsDual : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (S : Finset (B.HPlace ka K))
    (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), NondegenerateLevelContext l p S W →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ),
    x0 ∉ M → x0 ∉ S → x0.deg = 1 → IsHecke M ch → TrivAt x0 ch →
  ∀ A A' : Multiset (PadicAlgCl l), PartialLFunctionFactorization S g K0 om ψ pi (y0 j W 1) M ch A →
    PartialLFunctionFactorization S g K0 om ψ pi (y0 j W 1) M ch⁻¹ A' →
      A' = A.map fun a => (Nat.card ka : PadicAlgCl l) / a

def RootProductEpsilonSquare : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (S : Finset (B.HPlace ka K))
    (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), NondegenerateLevelContext l p S W →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ),
    x0 ∉ M → x0 ∉ S → x0.deg = 1 → IsHecke M ch → TrivAt x0 ch →
  ∀ A : Multiset (PadicAlgCl l), PartialLFunctionFactorization S g K0 om ψ pi (y0 j W 1) M ch A →
    A.prod = (epC g K0 om ψ pi M ch *
      ∏ v ∈ S \ HeckeConductorPlaces M ch, (ch (piE pi (Finsupp.single v 1)) : PadicAlgCl l)) ^ 2

def BFinOfL : Prop := LFunctionFactorizationWithLevel → InverseCharacterRootsDual → RootProductEpsilonSquare → GaussSumInverseCharacterProduct → FunctionFieldDivisorFiniteness → TrPow → EulerProductCoefficientIdentity → BFinStepL

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
