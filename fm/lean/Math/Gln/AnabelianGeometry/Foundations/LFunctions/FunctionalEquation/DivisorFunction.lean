import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Statement
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Kolchin.Statement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def hR {R : Type} [CommRing R] (a b : R) : ℕ → R
  | 0 => 1
  | 1 => a
  | n + 2 => a * hR a b (n + 1) - b * hR a b n

def laW {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommRing R] (sq : R)
    (yx : B.HPlace ka K → R) (E : B.HDiv ka K) : R :=
  if 0 ≤ E then
    ∏ x ∈ E.support, hR (sq ^ x.deg * yx x) ((Nat.card ka ^ x.deg : ℕ) : R) (E x).toNat
  else 0

def BLa : Prop :=
  ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K] (R : Type) [CommRing R] (sq : R)
    (yx : B.HPlace ka K → R), IsHeckeMultiplicative (laW sq yx)

def FrobeniusNormalisedTraceSq : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l W →
  ∀ s : HE.GK K →* (EllAdicAlgClosure l)ˣ, Continuous (fun g => (s g : EllAdicAlgClosure l)) →
    (∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) →
    (∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) →
  ∀ (x : B.HPlace ka K) (w : ValuationSubring (HE.Cl K)), HE.below w = x.1 →
    ∀ gg : HE.GK K, HE.FrobAt gg w → y0 j W s (frX x) ^ 2 = j (HE.tau W gg)

def B1P {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K)
    (om : (B.HPlace ka K → K) →ₗ[ka] ka) (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ)
    (y : HE.GK K → EllAdicAlgClosure l) (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (A : Multiset (PadicAlgCl l)) : Prop :=
  (∀ a ∈ A, ‖a‖ = 1) ∧ (A.card : ℤ) = 2 * cC g M ch ∧
    (∀ m : ℕ, 1 ≤ m → tS pi (HeckeConductorPlaces M ch) y ch m = -ps A m) ∧
    ‖A.prod - epC g K0 om ψ pi M ch ^ 2‖ ≤ ‖(l : PadicAlgCl l)‖ ^ 2

def GaloisRepHypotheses {l : ℕ} [Fact l.Prime] (p : ℕ) {K : Type} [Field K]
    {E : Type} [Field E] [Algebra ℚ_[l] E] [TopologicalSpace E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E) (s : HE.GK K →* (EllAdicAlgClosure l)ˣ) : Prop :=
  IsUnramifiedOneModCube l W ∧ ¬ TauEqFourOnGeometricPart p W ∧ Continuous (fun g => (s g : EllAdicAlgClosure l)) ∧
    (∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) ∧
    ∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2

def InverseCharacterReciprocalRoots : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E) (s : HE.GK K →* (EllAdicAlgClosure l)ˣ), GaloisRepHypotheses p j W s →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ),
    x0 ∉ M → x0.deg = 1 → IsHecke M ch → TrivAt x0 ch →
  ∀ A A' : Multiset (PadicAlgCl l), B1P g K0 om ψ pi (y0 j W s) M ch A →
    B1P g K0 om ψ pi (y0 j W s) M ch⁻¹ A' → A' = A.map fun a => (Nat.card ka : PadicAlgCl l) / a

def RootProductEqEpsilonSq : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E) (s : HE.GK K →* (EllAdicAlgClosure l)ˣ), GaloisRepHypotheses p j W s →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ),
    x0 ∉ M → x0.deg = 1 → IsHecke M ch → TrivAt x0 ch →
  ∀ A : Multiset (PadicAlgCl l), B1P g K0 om ψ pi (y0 j W s) M ch A →
    A.prod = epC g K0 om ψ pi M ch ^ 2

def DivisorFunctionFunctionalEquation : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E) (s : HE.GK K →* (EllAdicAlgClosure l)ˣ), GaloisRepHypotheses p j W s →
  ∀ (sq : EllAdicAlgClosure l), sq ^ 2 = (Nat.card ka : EllAdicAlgClosure l) → ∀ x0 : B.HPlace ka K, x0.deg = 1 →
    HeckeTwistFunctionalEquation g K0 om ψ pi x0 (laW sq fun x => y0 j W s (frX x))

def BFinOf : Prop := TwistedLFunctionPolynomial → InverseCharacterReciprocalRoots → RootProductEqEpsilonSq → GaussSumInverseCharacterProduct → HeckeCharacterModConductor → Eul → FunctionFieldDivisorFiniteness → Base → TrPow → DivisorFunctionFunctionalEquation

theorem laW_single {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommRing R]
    (sq : R) (yx : B.HPlace ka K → R) (x : B.HPlace ka K) :
    laW sq yx (Finsupp.single x 1) = sq ^ x.deg * yx x := by
  have h0 : (0 : B.HDiv ka K) ≤ Finsupp.single x 1 := fun v => by
    by_cases h : v = x
    · subst h; simp
    · simp [Ne.symm h]
  rw [laW, if_pos h0, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.prod_singleton]
  simp [hR]

theorem bOut_of (hSq : DeterminantSqrtExists) (hLa : BLa) (hTau : FrobeniusNormalisedTraceSq) (hFin : DivisorFunctionFunctionalEquation) : FunctionalEquationOfRepresentation := by
  intro l p _ hp hlp ka K _ _ _ _ _ hF E _ _ _ _ _ j W hW hD g K0 om hWD ψ hψ pi hpi x0 hx0
  obtain ⟨s, hsc, hs2, hs1⟩ := hSq l E j W hW
  obtain ⟨sq, hsq⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card ka : EllAdicAlgClosure l) (by norm_num : 0 < 2)
  refine ⟨laW sq fun x => y0 j W s (frX x), hLa ka K (EllAdicAlgClosure l) sq _,
    hFin l p hp hlp ka K g K0 om ψ pi ⟨hF, hWD, hψ, hpi⟩ E j W s ⟨hW, hD, hsc, hs2, hs1⟩ sq hsq x0 hx0,
    fun x w hw gg hg => ?_⟩
  rw [laW_single, mul_pow, ← pow_mul, mul_comm x.deg 2, pow_mul, hsq,
    hTau l p hp hlp ka K hF E j W hW s hsc hs2 hs1 x w hw gg hg]
  push_cast
  ring

theorem bOut_of_leaves (hSq : DeterminantSqrtExists) (hLa : BLa) (hTau : FrobeniusNormalisedTraceSq) (hFinOf : BFinOf) (h1 : TwistedLFunctionPolynomial)
    (h2 : InverseCharacterReciprocalRoots) (h3 : RootProductEqEpsilonSq) (hGG : GaussSumInverseCharacterProduct) (hC : HeckeCharacterModConductor) (hE : Eul) (hFL : FunctionFieldDivisorFiniteness) (hBa : Base) (hTP : TrPow) :
    FunctionalEquationOfRepresentation :=
  bOut_of hSq hLa hTau (hFinOf h1 h2 h3 hGG hC hE hFL hBa hTP)

end FunctionFieldLFunctionRoots
end G
end PadicSections
