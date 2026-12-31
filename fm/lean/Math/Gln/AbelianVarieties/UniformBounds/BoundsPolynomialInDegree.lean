import Gln.AbelianVarieties.UniformBounds.Statement

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds
open AbelianTheorem CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open scoped MatrixGroups
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {K : Ground} (X : ℕ) (A B : AbelianVariety K)

def Classes : Prop := ∃ l : List (AbelianVariety K), l.length ≤ X ∧ ∀ B : AbelianVariety K, B.dimension = A.dimension →
  (∃ f : A.toGrp ⟶ B.toGrp, (kernel (algebraMap K Algebraic) f).Finite) → ∃ C ∈ l, Nonempty (B.toGrp ≅ C.toGrp)

def Complement : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ f : A.toGrp ⟶ B.toGrp, kernel (algebraMap K Algebraic) f ⊆ {1} →
  ∃ f' : B.toGrp ⟶ A.toGrp, (f ≫ f').hom.hom = 𝟙 A.X ^ N

def Congruent : Prop := ∀ n, X < n → ∀ φ : Geo A → Geo B, OnTorsion n φ →
  (∀ s P, P ^ n = 1 → φ (act s P) = act s (φ P)) → (∀ P, P ^ n = 1 → φ P = 1 → P = 1) →
    ∃ f : A.toGrp ⟶ B.toGrp, (kernel (algebraMap K Algebraic) f).Finite

section
variable {A} {σ : K →+* ℂ} (u : (Fin A.dimension → ℂ) →+ Additive (A.Point σ))
def IsExponential : Prop := ∃ (U : _) (t : Fin A.dimension → Γ(A.X.left, U)), Function.Surjective u ∧
  (∀ V s, IsOpen {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => value (u z).toMul.left V s) {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V}) ∧
  ⊤ ≤ (u 0).toMul.left ⁻¹ᵁ U ∧ HasFDerivAt (fun z i => value (u z).toMul.left U (t i)) (ContinuousLinearMap.id ℂ _) 0

theorem isPeriods_iff (Λ) : A.IsPeriods σ Λ ↔
    ∃ u : _ →+ Additive (A.Point σ), u.ker = Λ ∧ IsExponential u :=
  ⟨fun ⟨u, U, t, a, b⟩ => ⟨u, a, U, t, b⟩, fun ⟨u, a, U, t, b⟩ => ⟨u, U, t, a, b⟩⟩

def OverGround {I : Type} [Fintype I] (P : Matrix (Fin A.dimension) I ℂ) (E : Matrix I I ℤ) : Prop :=
  ∀ τ : ℂ ≃+* ℂ, (∀ x, τ (σ x) = σ x) → ∀ n : ℕ, n ≠ 0 → ∀ m q : Fin 2 → I → ℤ,
    (∀ k, (u (P *ᵥ fun i => q k i / n)).toMul.left = specMap (τ : ℂ →+* ℂ) ≫ (u (P *ᵥ fun i => m k i / n)).toMul.left) →
      τ (Complex.exp (2 * Real.pi * Complex.I * ((m 0 ⬝ᵥ E *ᵥ m 1 : ℤ) / n))) =
        Complex.exp (2 * Real.pi * Complex.I * ((q 0 ⬝ᵥ E *ᵥ q 1 : ℤ) / n))
end

def Polarised : Prop := ∀ σ (u : _ →+ Additive (A.Point σ)), IsExponential u →
  ∃ (P : _) (j : DoubledSquareMatrix₂ A.dimension ℝ) (E : _), IsBasis u.ker P j ∧ Riemann j E ∧ E.det ≤ X ∧ OverGround u P E

def More : Prop := ∀ g d (K : Ground) [NumberField K] (A B : AbelianVariety K), finrank ℚ K ≤ d → A.dimension ≤ g →
  B.dimension ≤ g → Classes (bound g d) A ∧ Complement (bound g d) A B ∧ Congruent (bound g d) A B ∧
    Polarised (bound g d) A

def FewCommutativeHodgeGroupTori : Prop := ∀ g d, ∃ S : Finset (DoubledSquareMatrix₂ g ℝ), S.card ≤ bound g d ∧
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K), finrank ℚ K ≤ d → A.dimension = g → ∀ σ Λ P (j : DoubledSquareMatrix₂ g ℝ),
    A.IsPeriods σ Λ → IsBasis Λ P j → IsLieAbelian (hodge j) → ∃ P', ∃ j' ∈ S, IsBasis Λ P' j'

variable {A} in
def HasMatrix {n : ℕ} (e : Multiplicative (Fin 2 → ZMod n) →* Geo A) (s : Algebraic ≃ₐ[K] Algebraic)
    (a : Matrix (Fin 2) (Fin 2) (ZMod n)) : Prop := ∀ v, act s (e (ofAdd v)) = e (ofAdd (a *ᵥ v))

def OpenImage : Prop := ∃ M, 0 < M ∧ M ≤ X ∧ ∀ n ≠ 0, ∀ e : Multiplicative (Fin 2 → ZMod n) →* Geo A, Function.Injective e →
  (∀ a : SL(2, ZMod n), (∃ Y : Matrix (Fin 2) (Fin 2) (ZMod n), a.1 = 1 + M • Y) → ∃ s ∈ commutator _, HasMatrix e s a.1) ∧
    Nat.card (GL (Fin 2) (ZMod n)) ≤ X * Nat.card {a : GL (Fin 2) (ZMod n) | ∃ s, HasMatrix e s a.1}

def Serre : Prop := ∀ d (K : Ground) [NumberField K] (A : AbelianVariety K), finrank ℚ K ≤ d → A.dimension = 1 →
  IsEnd (bar A) ℤ → OpenImage (bound 1 d) A

end AbelianUniformBounds
