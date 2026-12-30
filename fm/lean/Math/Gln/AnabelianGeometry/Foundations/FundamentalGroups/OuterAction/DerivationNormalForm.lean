import Mathlib
noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Matrix Polynomial
section
variable {k R : Type} [Field k] [Ring R] [Algebra k R]
def IsDer (f : R →ₗ[k] R) : Prop := ∀ x y, f (x * y) = f x * y + x * f y
def IsDerivationOfDegree (A : ℕ → Submodule k R) (n : ℕ) (f : R →ₗ[k] R) : Prop := IsDer f ∧ ∀ m : ℕ, ∀ x ∈ A m, f x ∈ A (m + n)
def DetectsDerivations (A : ℕ → Submodule k R) (s : ℕ) (X : Fin 4 → R) : Prop := (∀ a, X a ∈ A s) ∧ Function.Injective (FreeAlgebra.lift k X) ∧ Subalgebra.center k R = ⊥ ∧
  ∀ (n : ℕ) (f : Fin 4 → R →ₗ[k] R), (∀ a, IsDerivationOfDegree A n (f a)) → ∑ a, f a (X a) ∈ Algebra.adjoin k (Set.range X) → ∀ a,
    (n = 0 → ∃ c : k, ∀ m : ℕ, ∀ x ∈ A m, f a x = (c * (m : k)) • x) ∧ (1 ≤ n → ∃ b ∈ Algebra.adjoin k (Set.range X), ∀ x, f a x = b * x - x * b)
def IsBasisOrAlternatingTriple (u : Fin 4 → k) : Prop := (∃ i, u = Pi.single i 1) ∨ ∃ i j m : Fin 4, i < j ∧ j < m ∧ u = Pi.single i 1 - Pi.single j 1 + Pi.single m 1
def FreeAlgebraWordSpan (k : Type) [Field k] (n : ℕ) : Submodule k (FreeAlgebra k (Fin 4)) :=
  Submodule.span k {y | ∃ w : List (Fin 4), w.length = n ∧ y = (w.map (FreeAlgebra.ι k)).prod}
def iu (u : Fin 4 → k) : FreeAlgebra k (Fin 4) := ∑ i, u i • FreeAlgebra.ι k i
def adjointLinearMap₃ (k : Type) [Field k] [Algebra k R] (b : R) : R →ₗ[k] R := LinearMap.mulLeft k b - LinearMap.mulRight k b
def RaisesDegreeAtMost (A : ℕ → Submodule k R) (n : ℕ) (c : R →ₗ[k] R) : Prop := ∀ m : ℕ, ∀ x ∈ A m, c x ∈ ⨆ j : Fin (n + 1), A (m + j)
end
def FourIndependentRowsLemma : Prop := ∀ (k I : Type) [Field k] (x : Matrix (Fin 4) I k), LinearIndependent k (fun i => x i) → ∀ φ : (Fin 4 → k) →ₗ[k] Matrix I I k,
  (∀ u, IsBasisOrAlternatingTriple u → ∃ a b : I → k, φ u = vecMulVec (u ᵥ* x) a + vecMulVec b (u ᵥ* x)) → ∃ a b : I → k, ∀ u, φ u = vecMulVec (u ᵥ* x) a + vecMulVec b (u ᵥ* x)
def FreeAlgebraHomogeneousRelation : Prop := ∀ (k : Type) [Field k] (n : ℕ), 1 ≤ n →
  (∀ w ∈ FreeAlgebraWordSpan k n, (∀ i : Fin 3, ∃ b c, w = FreeAlgebra.ι k i.castSucc * b + c * FreeAlgebra.ι k i.castSucc) → w = 0) ∧
  (∀ u : Fin 4 → k, u ≠ 0 → ∀ b ∈ FreeAlgebraWordSpan k n, ∀ c : k, b * iu u - iu u * b = c • iu u ^ (n + 1) → ∃ c' : k, b = c' • iu u ^ n) ∧
  ∀ θ : (Fin 4 → k) →ₗ[k] FreeAlgebra k (Fin 4), (∀ u, IsBasisOrAlternatingTriple u → ∃ b ∈ FreeAlgebraWordSpan k n, ∃ c : k, θ u = b * iu u - iu u * b + c • iu u ^ (n + 1)) →
    ∃ y ∈ FreeAlgebraWordSpan k n, ∀ u, θ u = y * iu u - iu u * y
def PadicDerivationIdentity : Prop := ∀ (l : ℕ) [Fact l.Prime] (R : Type) [Ring R] [Algebra ℤ_[l] R] (δ : R →ₗ[ℤ_[l]] R) (b : R) (a : ℤ_[l]), (∀ x y, δ (x * y) = δ x * y + x * δ y) →
  (∃ z : R, δ b = a • b + (l : ℤ_[l]) ^ 2 • z) → (∀ x, ∃ z : R, (δ ^ l) x = a ^ (l - 1) • δ x + (l : ℤ_[l]) • z) → ∀ M : ℕ, ∃ y z z' : R, y = b ^ M + (l : ℤ_[l]) • z ∧
    δ y + b * y - y * b = (M : ℤ_[l]) • (a • b ^ M + (l : ℤ_[l]) • z') ∧ ∀ I : TwoSidedIdeal R, b ∈ I → (∀ x ∈ I, δ x ∈ I) → 1 ≤ M → y ∈ I
def IsGradedWithDegreeOperator {k R : Type} [Field k] [Ring R] [Algebra k R] (A : ℕ → Submodule k R) (hd : R →ₗ[k] R) : Prop := iSupIndep A ∧ iSup A = ⊤ ∧ 1 ∈ A 0 ∧ (1 : R) ≠ 0 ∧
  (∀ m n : ℕ, ∀ x ∈ A m, ∀ y ∈ A n, x * y ∈ A (m + n)) ∧ ∀ m : ℕ, ∀ x ∈ A m, hd x = (m : k) • x
def ClassNormalForm : Prop := ∀ (k R : Type) [Field k] [Ring R] [Algebra k R] (A : ℕ → Submodule k R) (hd : R →ₗ[k] R) (s : ℕ) (X : Fin 4 → R), IsGradedWithDegreeOperator A hd → DetectsDerivations A s X → (s : k) ≠ 0 →
  ∀ (a : k) (u : Fin 4 → k) (U : R) (dd : R →ₗ[k] R), a ≠ 0 → u ≠ 0 → U = ∑ i, u i • X i → dd = a • hd + adjointLinearMap₃ k U → ∀ (n : ℕ) (f : R →ₗ[k] R), IsDer f → RaisesDegreeAtMost A n f →
  (∀ P : k[X], adjointLinearMap₃ k (aeval U P) = 0 → P.natDegree = 0) ∧ ∃ (c : k) (P : k[X]) (f' : R →ₗ[k] R), P.coeff 0 = 0 ∧ f = c • dd + adjointLinearMap₃ k (aeval U P) + f' ∧
    dd * adjointLinearMap₃ k (aeval U P) - adjointLinearMap₃ k (aeval U P) * dd = (a * (s : k)) • adjointLinearMap₃ k (aeval U (Polynomial.X * derivative P)) ∧
    ∀ (Q : k[X]) (m : ℕ), RaisesDegreeAtMost A m (dd * f' - f' * dd + adjointLinearMap₃ k (aeval U Q)) → f' = 0 ∨ s ≤ m ∧ RaisesDegreeAtMost A (m - s) f'
def HomogeneousRelationReduction : Prop := FourIndependentRowsLemma → FreeAlgebraHomogeneousRelation
def NfOf : Prop := FreeAlgebraHomogeneousRelation → ClassNormalForm
end OuterAction₂
end G
end PadicSections
