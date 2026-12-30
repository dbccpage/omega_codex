import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Defs
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def HeckeCharacterModConductor : Prop :=
  ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K] {R : Type} [CommMonoid R]
    (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* Rˣ), IsHecke M ch → IsHecke (HeckeConductorPlaces M ch) ch

def BId : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (l : ℕ) [Fact l.Prime] (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (M : Finset (B.HPlace ka K)) (h : B.HDiv ka K → (PadicAlgCl l)ˣ),
    (∀ D D', h (D + D') = h D * h D') → (∃ n : ℕ, 0 < n ∧ ∀ D, h D ^ n = 1) →
    (∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ M, v.1.valuation (a - 1) < 1) → h D = 1) →
    ∃ ch : Ide ka K →* (PadicAlgCl l)ˣ, IsHecke M ch ∧
      (∀ D : B.HDiv ka K, (∀ v ∈ M, D v = 0) → ch (piE pi D) = h D) ∧
      ∀ ch' : Ide ka K →* (PadicAlgCl l)ˣ, IsHecke M ch' →
        (∀ D : B.HDiv ka K, (∀ v ∈ M, D v = 0) → ch' (piE pi D) = h D) → ch' = ch

def GaloisCharacterReciprocity : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (M : Finset (B.HPlace ka K)) (et : HE.GK K →* (PadicAlgCl l)ˣ),
    IsOpen ((et.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → (∀ x ∈ M, HE.below w ≠ x.1) →
      ∀ i, HE.InertAt i w → et i = 1) →
    (∃ n : ℕ, 0 < n ∧ (¬ p ∣ n ∨ M = ∅) ∧ ∀ g, et g ^ n = 1) →
    ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ M, v.1.valuation (a - 1) < 1) →
      ∏ x ∈ D.support, et (frX x) ^ D x = 1

def HeckeCharacterHasGaloisCharacter : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ),
    x0 ∉ M → x0.deg = 1 → IsHecke M ch → TrivAt x0 ch →
    ∃ et et' etp : HE.GK K →* (PadicAlgCl l)ˣ, GalOf pi M ch et ∧ et = et' * etp ∧
      IsOpen ((et'.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) ∧
      (∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ ∀ g, et' g ^ n = 1) ∧
      IsOpen ((etp.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) ∧
      ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → etp i = 1

def HeckeFunctionalEquationCoeff : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), IsHecke M ch →
    (∃ (E : B.HDiv ka K) (u : Ide ka K), E.deg = 0 ∧ IsUnitAtAllPlaces u ∧ ch (piE pi E * u) ≠ 1) →
    ∀ j : ℤ, cf pi (fun _ => (1 : PadicAlgCl l)) ch (HeckeConductorPlaces M ch) (cC g M ch - j) =
      (Nat.card ka : PadicAlgCl l) ^ (g - 1 - j) * HeckeGaussSum₂ ψ om pi K0 ch⁻¹ (HeckeConductorPlaces M ch) *
        cf pi (fun _ => (1 : PadicAlgCl l)) ch⁻¹ (HeckeConductorPlaces M ch) j

def GaussSumInverseCharacterProduct : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), IsHecke M ch →
    HeckeConductorPlaces M ch⁻¹ = HeckeConductorPlaces M ch ∧
    HeckeGaussSum₂ ψ om pi K0 ch (HeckeConductorPlaces M ch) * HeckeGaussSum₂ ψ om pi K0 ch⁻¹ (HeckeConductorPlaces M ch) =
      (Nat.card ka : PadicAlgCl l) ^ (fD (HeckeConductorPlaces M ch)).deg

def DeterminantSqrtExists : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] {C : Type} [Field C] (E : Type) [Field E] [Algebra ℚ_[l] E]
    [FiniteDimensional ℚ_[l] E] [TopologicalSpace E] [IsModuleTopology ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l W →
    ∃ s : HE.GK C →* (EllAdicAlgClosure l)ˣ, Continuous (fun g => (s g : EllAdicAlgClosure l)) ∧
      (∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) ∧
      ∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2

def y0 {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (s : HE.GK C →* (EllAdicAlgClosure l)ˣ) (g : HE.GK C) : EllAdicAlgClosure l :=
  j (Matrix.trace (W g : Matrix (Fin 2) (Fin 2) E)) / (s g : EllAdicAlgClosure l)

def TwistedLFunctionPolynomial : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l W → ¬ TauEqFourOnGeometricPart p W →
  ∀ s : HE.GK K →* (EllAdicAlgClosure l)ˣ, Continuous (fun g => (s g : EllAdicAlgClosure l)) →
    (∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) →
    (∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ),
    x0 ∉ M → x0.deg = 1 → IsHecke M ch → TrivAt x0 ch →
    ∃ A : Multiset (PadicAlgCl l), (∀ a ∈ A, ‖a‖ = 1) ∧ (A.card : ℤ) = 2 * cC g M ch ∧
      (∀ m : ℕ, 1 ≤ m → tS pi (HeckeConductorPlaces M ch) (y0 j W s) ch m = -ps A m) ∧
      ‖A.prod - epC g K0 om ψ pi M ch ^ 2‖ ≤ ‖(l : PadicAlgCl l)‖ ^ 2

end FunctionFieldLFunctionRoots
end G
end PadicSections
