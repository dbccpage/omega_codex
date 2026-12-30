import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteSupport.SheafRepresentation
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement

noncomputable section

namespace PadicSections
namespace G
namespace FiniteSupportSections

open FunctionFieldLFunctionRoots HR

def contragredientDeckRep {l : ℕ} {k' : Type} [Field k'] {O : Type} [CommRing O]
    (A : (MarkedLineTower l (a0 k') ≃+* MarkedLineTower l (a0 k')) → Matrix.GeneralLinearGroup (Fin 2) O)
    (hA : ∀ g h : MarkedLineGaloisGroup l (a0 k'), A (g * h).toRingEquiv = A g.toRingEquiv * A h.toRingEquiv) :
    Representation O (MarkedLineGaloisGroup l (a0 k')) (Fin 2 → O) where
  toFun g := Matrix.toLin' ((A (g⁻¹).toRingEquiv : Matrix (Fin 2) (Fin 2) O).transpose)
  map_one' := by
    have h1 : A (1 : MarkedLineGaloisGroup l (a0 k')).toRingEquiv = 1 := by
      have := hA 1 1
      simp only [mul_one] at this
      exact (mul_eq_left.mp this.symm)
    simp [h1]
    rfl
  map_mul' g h := by
    rw [mul_inv_rev, hA, Units.val_mul, Matrix.transpose_mul, Matrix.toLin'_mul]
    rfl

def transposeFrobeniusMap {l : ℕ} {k' : Type} [Field k'] {O : Type} [CommRing O]
    (A : (MarkedLineTower l (a0 k') ≃+* MarkedLineTower l (a0 k')) → Matrix.GeneralLinearGroup (Fin 2) O)
    (ph : MarkedLineTower l (a0 k') ≃+* MarkedLineTower l (a0 k')) : (Fin 2 → O) →ₗ[O] (Fin 2 → O) :=
  Matrix.toLin' ((A ph : Matrix (Fin 2) (Fin 2) O).transpose)


def PadicIntegralClosureIsDVR : Prop :=
  (∀ (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (s : ℕ),
    ∃ E' : IntermediateField ℚ_[l] (EllAdicAlgClosure l), FiniteDimensional ℚ_[l] E' ∧
      (∀ x : E, j x ∈ E') ∧ ∀ z : EllAdicAlgClosure l, z ^ (l ^ s) = 1 → z ∈ E') ∧
  ∀ (l : ℕ) [Fact l.Prime] (K : Type) [Field K] [Algebra ℚ_[l] K] [Algebra ℤ_[l] K]
    [IsScalarTower ℤ_[l] ℚ_[l] K] [FiniteDimensional ℚ_[l] K],
    IsDiscreteValuationRing (integralClosure ℤ_[l] K) ∧
      Module.Finite ℤ_[l] (integralClosure ℤ_[l] K)

def AuxiliaryPrimeStatement₂ : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (k' : Type) [Field k'] [IsAlgClosed k'] [CharP k' p] (q s : ℕ), (∃ D : ℕ, 1 ≤ D ∧ q = p ^ D) →
    l ^ s ∣ q - 1 → ∀ (b : Bool) (r : MarkedLineTower l (a0 k')),
    r ^ (l ^ s) = (if b then tM l (a0 k') else 1 - tM l (a0 k')) →
  ∃ ka : (MarkedLineTower l (a0 k') ≃+* MarkedLineTower l (a0 k')) → k',
    (∀ ps, FsPi l q ps → ps r = cM l (a0 k') (ka ps) * r ∧ ka ps ^ (l ^ s) = 1) ∧
    (∀ ps₁ ps₂, FsPi l q ps₁ → FsPi l q ps₂ → ka (ps₁ * ps₂) = ka ps₁ * ka ps₂) ∧
    (∀ ps, FsPi l q ps → ps r = r → ka ps = 1) ∧
    (∀ ps, FsPi l q ps → ∀ m : ℕ, 1 ≤ m → ActsAsPowOnConstants l (a0 k') (q ^ m) ps →
      ∀ y : k', y ≠ 0 → y ≠ 1 →
      ∀ W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS (a0 k')),
        twOverSet k' (RatFunc k') {V | OverPt (some y) V} _ W.1 → (∀ x, ps x ∈ W.1 ↔ x ∈ W.1) →
        ka ps = (if b then y else 1 - y) ^ ((q ^ m - 1) / l ^ s)) ∧
    ∀ x : Option k', (x = none ∨ x = if b then some 0 else some 1) →
    ∀ W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS (a0 k')),
      twOverSet k' (RatFunc k') {V | OverPt x V} _ W.1 →
      ∀ c ∈ twStab W, (Subgroup.zpowers c).topologicalClosure = twStab W →
        orderOf (ka (c : MarkedLineGaloisGroup l (a0 k')).toRingEquiv) = l ^ s

def LefschetzFormulaAtCusp : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (k' : Type) [Field k'] [IsAlgClosed k'] [CharP k' p], PadicSections.V.IsAlgebraicOverFiniteField k' →
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O]
    [Module.Finite ℤ_[l] O] (q : ℕ), (∃ D : ℕ, 1 ≤ D ∧ q = p ^ D) →
  ∀ (A : (MarkedLineTower l (a0 k') ≃+* MarkedLineTower l (a0 k')) → Matrix.GeneralLinearGroup (Fin 2) O),
    (∀ ps₁ ps₂, FsPi l q ps₁ → FsPi l q ps₂ → A (ps₁ * ps₂) = A ps₁ * A ps₂) →
  ∀ (hA : ∀ g h : MarkedLineGaloisGroup l (a0 k'), A (g * h).toRingEquiv = A g.toRingEquiv * A h.toRingEquiv),
    (∀ c : ℕ, ∃ X : Set (MarkedLineTower l (a0 k')), X.Finite ∧ ∀ ps, FsPi l q ps → (∀ x ∈ X, ps x = x) →
      ∀ i k, (A ps : Matrix (Fin 2) (Fin 2) O) i k - (1 : Matrix (Fin 2) (Fin 2) O) i k ∈
        Ideal.span {(l : O) ^ c}) →
  ∀ ph, FsPi l q ph → ActsAsPowOnConstants l (a0 k') q ph →
  ∀ T : CurveTraceFormula.Z1 (contragredientDeckRep A hA) →ₗ[O] CurveTraceFormula.Z1 (contragredientDeckRep A hA),
    (∀ z g g', twIsConj ph g g' → (T z).1 g' = (transposeFrobeniusMap A ph).dualMap (z.1 g)) →
  ∀ m : ℕ, 1 ≤ m → ∀ ps : k' → (MarkedLineTower l (a0 k') ≃+* MarkedLineTower l (a0 k')),
    (∀ y : k', y ^ (q ^ m) = y → y ≠ 0 → y ≠ 1 →
      FsPi l q (ps y) ∧ ActsAsPowOnConstants l (a0 k') (q ^ m) (ps y) ∧
      ∃ W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS (a0 k')),
        twOverSet k' (RatFunc k') {V | OverPt (some y) V} _ W.1 ∧ ∀ x, ps y x ∈ W.1 ↔ x ∈ W.1) →
    ∑ᶠ y ∈ {y : k' | y ^ (q ^ m) = y ∧ y ≠ 0 ∧ y ≠ 1},
        Matrix.trace (A (ps y) : Matrix (Fin 2) (Fin 2) O) =
      (q : O) ^ m * (Matrix.trace (A (ph ^ m) : Matrix (Fin 2) (Fin 2) O) -
        LinearMap.trace O _ (T ^ m))

def FreeModuleEigenvalueLemma : Prop :=
  ∀ (O K : Type) [CommRing O] [IsDomain O] [Field K] [IsAlgClosed K] [CharZero K] [Algebra O K],
    Function.Injective (algebraMap O K) →
  ∀ (N : Type) [AddCommGroup N] [Module O N] [Module.Free O N] [Module.Finite O N]
    (T : N →ₗ[O] N) (q : O) (P : Matrix (Fin 2) (Fin 2) K) (mu₁ mu₂ : K), q ≠ 0 →
    (∀ m : ℕ, 1 ≤ m → algebraMap O K q ^ m * algebraMap O K (LinearMap.trace O N (T ^ m)) =
      algebraMap O K q ^ m * Matrix.trace (P ^ m) + mu₁ ^ m + mu₂ ^ m) →
    ((P.det ≠ 0 → mu₁ ≠ 0 → mu₂ ≠ 0 → 4 ≤ Module.finrank O N) ∧
     ∀ (La : N →ₗ[O] K) (la : K), La ≠ 0 → (∀ n, algebraMap O K q * La (T n) = la * La n) →
       la ≠ 0 → la = mu₁ ∨ la = mu₂ ∨ (P - (la / algebraMap O K q) • 1).det = 0)

def TripodDeckTwoGenerators : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (k' : Type) [Field k'] [IsAlgClosed k'] [CharP k' p],
  ∀ W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS (a0 k')),
    twOverSet k' (RatFunc k') (ptS (a0 k')) _ W.1 →
    ∀ c ∈ twStab W, (Subgroup.zpowers c).topologicalClosure = twStab W →
      ∃ x' : MarkedLineGaloisGroup l (a0 k'), (Subgroup.closure {c, x'}).topologicalClosure = ⊤

end FiniteSupportSections
end G
end PadicSections
