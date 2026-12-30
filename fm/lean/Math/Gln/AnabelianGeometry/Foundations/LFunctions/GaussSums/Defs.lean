import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace LevelLFunctionRoots

class Lvl where
  Zs : ∀ (K : Type) [Field K], Set (ValuationSubring K)
  H : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K], Finset (B.HPlace ka K) → (Ide ka K →* (PadicAlgCl l)ˣ) → Prop
  fz : ∀ {ka K : Type} [Field ka] [Field K] [Algebra ka K], Finset (B.HPlace ka K) → B.HDiv ka K
  gs : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K], AddChar ka (PadicAlgCl l) → ((B.HPlace ka K → K) →ₗ[ka] ka) →
    (B.HPlace ka K → Kˣ) → B.HDiv ka K → (Ide ka K →* (PadicAlgCl l)ˣ) → Finset (B.HPlace ka K) → PadicAlgCl l
  sub : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), H M ch → ∀ v ∈ Zs K, ∃ x ∈ M, x.1 = v
  three : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), H M ch → 3 ≤ M.card
  cond : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), H M ch → H (HeckeConductorPlaces M ch) ch
  inv : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), H M ch → H M ch⁻¹
  pow : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), H M ch → ∀ k : ℕ, H M (ch ^ l ^ k)

variable [Lvl]

def IsAboveNoPlaceOfSet {C : Type} [Field C] (w : ValuationSubring (HE.Cl C)) : Prop := w ≠ ⊤ ∧ HE.below w ∉ Lvl.Zs C

def GoodW (l : ℕ) [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    [TopologicalSpace E] (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E) : Prop :=
  ((∀ i j, Continuous fun g => (W g : Matrix (Fin 2) (Fin 2) E) i j) ∧
    ∀ w : ValuationSubring (HE.Cl C), IsAboveNoPlaceOfSet w → ∀ g, HE.InertAt g w → W g = 1) ∧
    ∀ g i j, InPowMulIntegralClosure l 3 ((W g : Matrix (Fin 2) (Fin 2) E) i j - (1 : Matrix (Fin 2) (Fin 2) E) i j)

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def IsHecke {l : ℕ} [Fact l.Prime] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ) : Prop :=
  (∃ n : ℕ, 0 < n ∧ ∀ x, ch x ^ n = 1) ∧ Lvl.H M ch

def fD (f : Finset (B.HPlace ka K)) : B.HDiv ka K := Lvl.fz f

def LevelGaussSum {l : ℕ} [Fact l.Prime] (ψ : AddChar ka (PadicAlgCl l)) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (pi : B.HPlace ka K → Kˣ) (K0 : B.HDiv ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (f : Finset (B.HPlace ka K)) : PadicAlgCl l := Lvl.gs ψ om pi K0 ch f

def SatisfiesFunctionalEquation {l : ℕ} [Fact l.Prime] (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ) (x0 : B.HPlace ka K)
    (la : B.HDiv ka K → PadicAlgCl l) : Prop :=
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), x0 ∉ M → IsHecke M ch →
    TrivAt x0 ch → ∀ j : ℤ,
      LevelGaussSum ψ om pi K0 ch (HeckeConductorPlaces M ch) * (Nat.card ka : PadicAlgCl l) ^ (-j) *
                     cf pi la ch (HeckeConductorPlaces M ch) j =
        LevelGaussSum ψ om pi K0 ch⁻¹ (HeckeConductorPlaces M ch) *
                       (Nat.card ka : PadicAlgCl l) ^ (-(2 * (2 * g - 2 + (fD (HeckeConductorPlaces M ch)).deg) - j)) *
          cf pi la ch⁻¹ (HeckeConductorPlaces M ch) (2 * (2 * g - 2 + (fD (HeckeConductorPlaces M ch)).deg) - j)

def cC {R : Type} [CommMonoid R] (g : ℤ) (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* Rˣ) : ℤ :=
  2 * g - 2 + (fD (HeckeConductorPlaces M ch)).deg

def epC {l : ℕ} [Fact l.Prime] (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ) (M : Finset (B.HPlace ka K))
    (ch : Ide ka K →* (PadicAlgCl l)ˣ) : PadicAlgCl l :=
  (Nat.card ka : PadicAlgCl l) ^ (g - 1) * LevelGaussSum ψ om pi K0 ch⁻¹ (HeckeConductorPlaces M ch)

def LevelHeckeToGaloisCharacter : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ),
    x0 ∉ M → x0.deg = 1 → IsHecke M ch → TrivAt x0 ch →
    ∃ et : HE.GK K →* (PadicAlgCl l)ˣ, GalOf pi M ch et

def LevelGaussSumInverseProduct : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), IsHecke M ch →
    HeckeConductorPlaces M ch⁻¹ = HeckeConductorPlaces M ch ∧
    LevelGaussSum ψ om pi K0 ch (HeckeConductorPlaces M ch) * LevelGaussSum ψ om pi K0 ch⁻¹ (HeckeConductorPlaces M ch) =
      (Nat.card ka : PadicAlgCl l) ^ (fD (HeckeConductorPlaces M ch)).deg

def BSqD : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] {C : Type} [Field C] (E : Type) [Field E] [Algebra ℚ_[l] E]
    [FiniteDimensional ℚ_[l] E] [TopologicalSpace E] [IsModuleTopology ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E), GoodW l W →
    ∃ s : HE.GK C →* (EllAdicAlgClosure l)ˣ, Continuous (fun g => (s g : EllAdicAlgClosure l)) ∧
      (∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) ∧
      ∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2

def LevelTwistedLFunctionPolynomial : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), GoodW l W → ¬ TauEqFourOnGeometricPart p W →
  ∀ s : HE.GK K →* (EllAdicAlgClosure l)ˣ, Continuous (fun g => (s g : EllAdicAlgClosure l)) →
    (∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) →
    (∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ),
    x0 ∉ M → x0.deg = 1 → IsHecke M ch → TrivAt x0 ch →
    ∃ A : Multiset (PadicAlgCl l), (∀ a ∈ A, ‖a‖ = 1) ∧ (A.card : ℤ) = 2 * cC g M ch ∧
      (∀ m : ℕ, 1 ≤ m → tS pi (HeckeConductorPlaces M ch) (y0 j W s) ch m = -ps A m) ∧
      ‖A.prod - epC g K0 om ψ pi M ch ^ 2‖ ≤ ‖(l : PadicAlgCl l)‖ ^ 2

end LevelLFunctionRoots
end FunctionFieldLFunctionRoots
end G
end PadicSections
