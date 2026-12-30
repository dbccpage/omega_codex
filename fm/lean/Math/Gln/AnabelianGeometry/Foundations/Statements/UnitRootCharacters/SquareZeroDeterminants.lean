import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.ValuationReduction

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Field L] [Algebra ka k] [Algebra k L] [Algebra K L] (T : UnitRootTestData ka K k) (D : DualNodeData k L T.m)
def DualNodeData.P (n : ℤ) : Submodule k L := B.LSp (Finsupp.single D.a₀ n : B.HDiv k L)
def DualNodeData.IsLevelConditionFiltration (C c₀ : ℕ) (St : ℕ → Submodule k L) (La : L →ₗ[k] L) : Prop :=
  (∀ m n : ℕ, Module.finrank k (DualNodeData.P T D n) ≤ Module.finrank k (St m ⊓ DualNodeData.P T D n : Submodule k L) + C * (m + C)) ∧
  (∀ m n : ℕ, T.δ ≤ m → ∀ ψ ∈ St (m + n), ∀ ψ' ∈ DualNodeData.P T D n, ψ * ψ' ∈ St m ∧ La (ψ * ψ') = ψ' * La ψ) ∧ ∀ ψ ∈ St T.δ ⊓ DualNodeData.P T D T.s, La ψ ∈ D.z.1 ∧
    (ψ ∉ DualNodeData.P T D (Nat.card ka * (T.δ - c₀ : ℤ) + 1) → La ψ ≠ 0 ∧ dvF k (La ψ) D.z ≤ T.s + C)
def DualNodeData.One (b j₀ : ℕ) (St : ℕ → Submodule k L) (La : L →ₗ[k] L) : Prop := ∀ (τ : Polynomial (MvPolynomial (Fin T.m) k)) (N r n : ℕ) (ψ ψ' : Fin r → L), T.Tau (2 * b) τ → 3 * b + 1 < N →
  r = N + 1 - T.g.toNat + j₀ → (∀ a, ψ a ∈ St (T.δ + n) ⊓ DualNodeData.P T D (T.s - 1 - n) ∧ ψ' a ∈ DualNodeData.P T D n) →
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (_ : Module.Finite k R) (γ : Fin T.m → R) (lam : R →ₗ[k] k) (w : Polynomial R), (∀ a, IsNilpotent (γ a)) ∧ T.IsSquareZeroTuple γ ∧ ∀ x : ℚ,
    lam (w.sum fun s a => a * ∑ d ∈ Finset.HasAntidiagonal.antidiagonal (N + s), MvPolynomial.aeval γ (τ.coeff d.1) * (DualNodeData.ShiftedDegreeHahnSeries T D γ d.2).coeff x) =
      ((∏ l : Fin r, DualNodeData.th T D (l + 1) D.g₀) * (Matrix.of fun a l : Fin r => DualNodeData.th T D (l + 1) (ψ' a)).det *
        (Matrix.of fun a l : Fin r => DualNodeData.th T D (l + 1) (if (l : ℕ) + 1 = r then La (ψ a) else ψ a)).det : HahnSeries ℚ k).coeff x
end
def SquareZeroDeterminantProperty : Prop := ∀ p b : ℕ, p.Prime → ∃ C : ℕ, ∀ c₀ δ₀ : ℕ, C + c₀ ≤ δ₀ → ∃ f₀, ForAllFiniteConstantFields p fun ka K k _ _ _ _ _ f => ∀ T₀ : UnitRootTestData ka K k, f₀ ≤ f → T₀.IsBoundedTestData p b → ∃ (δ m : ℕ) (ε : Fin m → K) (T : UnitRootTestData ka K k),
  T = {T₀ with δ := δ, m := m, e := ε} ∧ δ₀ ≤ δ ∧ δ ≤ δ₀ + C * (c₀ + 1) ∧ T.IsBoundedTestData p b ∧ ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra K L) (c : GeometricCurveData ka K k L) (D : DualNodeData k L T.m),
    DualNodeData.IsCompatibleDualData T c D ∧ ∃ j₀ ≤ C, ∃ St La, DualNodeData.IsLevelConditionFiltration T D C c₀ St La ∧ DualNodeData.One T D b j₀ St La
def SquareZeroDeterminantProduct : Prop := ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A] (U : Submodule k A) [Module.Finite k U] (r : ℕ) (ψ ψ' : Fin r → A) (h : ∀ a a', ψ a * ψ' a' ∈ U),
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (_ : Module.Finite k R) (G : Module.Dual k U →ₗ[k] R) (lam : R →ₗ[k] k), (∀ l, IsNilpotent (G l)) ∧
    (∀ (n : ℕ) (e : Module.Basis (Fin n) k U) (μ : A →ₗ[k] k), ∑ i, ∑ j, μ ((e i : A) * e j) • (G (e.coord i) * G (e.coord j)) = 0) ∧
    (∀ (n : ℕ) (l : Fin n → Module.Dual k U), n ≠ r → lam (∏ i, G (l i)) = 0) ∧ ∀ l : Fin r → Module.Dual k U, lam (∏ i, G (l i)) =
      ∑ σ : Equiv.Perm (Fin r), ∑ σ' : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ * Equiv.Perm.sign σ' : ℤˣ) : ℤ) • ∏ i, l i ⟨ψ (σ i) * ψ' (σ' i), h _ _⟩
def HahnMatrixOrderBound : Prop := ∀ (k : Type) [Field k] (r : ℕ) (M : Matrix (Fin r) (Fin r) (HahnSeries ℚ k)) (o : Fin r → Fin r → ℚ), (∀ a l, (o a l : WithTop ℚ) ≤ (M a l).orderTop) →
  (∀ a, (M a a).orderTop = o a a) → (∀ σ : Equiv.Perm (Fin r), σ ≠ 1 → ∑ a, o a a < ∑ a, o (σ a) a) → M.det.orderTop = (∑ a, o a a : ℚ)
def SquareZeroLevelReduction : Prop := CzE → G0 → PW → SquareZeroDeterminantProduct → SquareZeroDeterminantProperty
def SquareZeroDeterminantReduction : Prop := SquareZeroDeterminantProperty → HahnMatrixOrderBound → SubspaceValuationAtPlace → IntegerSequenceExistsOfBound → ShiftedDegreeThirdProperty

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
