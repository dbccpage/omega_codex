import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.GeometricCurve
import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.AffineHyperplaneProduct

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Field L] [Algebra ka k] [Algebra k L] [Algebra K L] {R : Type} [CommRing R] [Algebra k R]
def UnitRootTestData.DegreeCharacterHahnSeries (T : UnitRootTestData ka K k) (μ : ℕ) (X : Ide ka K →* Rˣ) (Rp : ℕ → Finset (B.HDiv ka K)) (N : ℕ) : HahnSeries ℚ R :=
  ∑ D ∈ Rp N, ∑ᶠ u, (X (piE T.pi D * unitIdeleRepresentative {T.a₀} μ u) : R) • (T.xi μ N D (unitIdeleRepresentative {T.a₀} μ u) 0).map (algebraMap k R)
def UnitRootTestData.IsSquareZeroTuple (T : UnitRootTestData ka K k) (γ : Fin T.m → R) : Prop := ∀ lam : K →ₗ[ka] ka, ∑ i, ∑ j, algebraMap ka k (lam (T.e i * T.e j)) • (γ i * γ j) = 0
structure DualNodeData (k L : Type) [Field k] [Field L] [Algebra k L] (m : ℕ) where
  (θ : L →ₐ[k] HahnSeries ℚ k) (z a₀ : B.HPlace k L) (g₀ : L) (E : B.HDiv k L) (n : ℕ) (ξ : Option (Fin n) → B.HPlace k L → L)
  (Γ : Option (Fin n) → Option (Fin m) → L) (A : Option (Fin n) → Option (Fin m) → Fin n → k)
variable (T : UnitRootTestData ka K k) (c : GeometricCurveData ka K k L) (D : DualNodeData k L T.m)
def DualNodeData.IsCompatibleDualData : Prop := c.IsGeometricCurve T.g T.K0 T.om ∧ (∀ w, D.θ (algebraMap K L w) = T.θ w) ∧ c.bl D.z = T.z ∧ c.bl D.a₀ = T.a₀ ∧ D.g₀ ≠ 0 ∧ D.E D.z = 0 ∧ D.E D.a₀ = 0 ∧
  (∀ x, dvF k D.g₀ x = (Finsupp.single D.z 1 - Finsupp.single D.a₀ 1 + D.E : B.HDiv k L) x - Nat.card ka * D.E (c.fr x)) ∧
  (∀ v, v ≠ T.z → v ≠ T.a₀ → c.SectionNormAtPlace T.pi (-D.E) (fun _ : Unit => (1 : k)) (fun _ => D.g₀) v = T.χ (piE T.pi (Finsupp.single v 1))) ∧
  D.ξ none = Pi.single D.z 1 ∧ (∀ a, (Function.support (D.ξ (some a))).Finite ∧ D.ξ (some a) D.z = 0) ∧
  (∀ η ∈ PadicSections.K.RepartitionSpace k L, ∃! y : Fin D.n → k, ∃ f, η - PadicSections.K.PrincipalRepartition k f - ∑ a, y a • D.ξ (some a) ∈ PadicSections.K.RrA (D.E - Finsupp.single D.a₀ (T.δ : ℤ))) ∧
  ∀ a i, (fun x => c.φ (D.ξ a (c.fr x)) * i.elim 1 (fun i => algebraMap K L (T.e i)) / D.g₀) - PadicSections.K.PrincipalRepartition k (D.Γ a i) - ∑ b, D.A a i b • D.ξ (some b) ∈
    PadicSections.K.RrA (D.E - Finsupp.single D.a₀ (T.δ : ℤ))
def DualNodeData.th (l : ℕ) (f : L) : HahnSeries ℚ R := Classical.epsilon fun y => ∀ r : ℚ, y.coeff r = algebraMap k R ((D.θ f).coeff ((Nat.card ka : ℚ) ^ l * r))
def DualNodeData.DualNodeMatrixEntry (γ : Fin T.m → R) (a : Option (Fin D.n)) (b : Fin D.n) : Polynomial R := Polynomial.X * Polynomial.C (algebraMap k R (D.A a none b) - ∑ i, D.A a (some i) b • γ i)
def DualNodeData.rr (γ : Fin T.m → R) (a : Option (Fin D.n)) : Polynomial R := a.elim (1 - Matrix.of fun a b => DualNodeData.DualNodeMatrixEntry T D γ (some a) b).det
  (Matrix.vecMul (DualNodeData.DualNodeMatrixEntry T D γ none) (1 - Matrix.of fun a b => DualNodeData.DualNodeMatrixEntry T D γ (some a) b).adjugate)
def DualNodeData.ShiftedDegreeHahnSeries (γ : Fin T.m → R) (N : ℕ) : HahnSeries ℚ R := ∑ j ∈ Finset.range (D.n + 1), ∑ a, (DualNodeData.rr T D γ a).coeff j •
  ((DualNodeData.th T D (N + 1 - T.g.toNat + j) (D.Γ a none) - ∑ i, γ i • DualNodeData.th T D (N + 1 - T.g.toNat + j) (D.Γ a (some i))) *
    ∏ l ∈ Finset.Icc 1 (N + 1 - T.g.toNat + j), DualNodeData.th T D l D.g₀ * (1 + ∑ i, γ i • DualNodeData.th T D l (algebraMap K L (T.e i))))
end
def ShiftedDegreeFirstProperty : Prop := ∀ p b : ℕ, p.Prime → ForAllFiniteConstantFields p fun ka K k _ _ _ _ _ f => ∀ (T : UnitRootTestData ka K k) (R : Type) [CommRing R] [Algebra k R] (γ : Fin T.m → R) μ X Rp e Ψ (i N : ℕ), T.IsBoundedTestData p b → T.XX γ μ X Rp →
  e ≤ 1 → OrP p f e Ψ → 0 < i → i < f → T.g + 1 < N → T.y Ψ (p ^ i) μ X Rp N =
    (-1) ^ p * ∑ D ∈ Rp N, ∑ᶠ u, Ψ (T.xi μ N D (unitIdeleRepresentative {T.a₀} μ u) 0 ^ p ^ i) • (X (piE T.pi D * unitIdeleRepresentative {T.a₀} μ u) : R) ^ p ^ i
def ShiftedDegreeSecondProperty : Prop := ∀ p b : ℕ, p.Prime → ForAllFiniteConstantFields p fun ka K k _ _ _ _ _ f => ∀ (T : UnitRootTestData ka K k) (L : Type) [Field L] [Algebra k L] [Algebra K L] (c : GeometricCurveData ka K k L) (D : DualNodeData k L T.m)
  (R : Type) [CommRing R] [Algebra k R] [Module.Finite k R] (γ : Fin T.m → R) μ X Rp (N₁ : ℕ), b + 2 ≤ f → T.IsBoundedTestData p b → 2 ≤ T.δ → DualNodeData.IsCompatibleDualData T c D → T.XX γ μ X Rp → T.IsSquareZeroTuple γ →
  ∃ un : Rˣ, ∀ N ≤ N₁, T.g + 1 < N → ∀ r : ℚ, r * p ^ b < 1 → (T.DegreeCharacterHahnSeries μ X Rp N).coeff r = un * (DualNodeData.ShiftedDegreeHahnSeries T D γ N).coeff r
def ShiftedDegreeThirdProperty : Prop := ∀ (p b C : ℕ) (e : ℚ), p.Prime → 0 < e → e ≤ 1 → ∃ δ₁ f₀ : ℕ, ForAllFiniteConstantFields p fun ka K k _ _ _ _ _ f => ∀ T₀ : UnitRootTestData ka K k, f₀ ≤ f → T₀.IsBoundedTestData p b → ∃ (δ m : ℕ) (ε : Fin m → K) (T : UnitRootTestData ka K k),
  T = {T₀ with δ := δ, m := m, e := ε} ∧ C < δ ∧ δ ≤ δ₁ ∧ T.IsBoundedTestData p b ∧ ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra K L) (c : GeometricCurveData ka K k L) (D : DualNodeData k L T.m), DualNodeData.IsCompatibleDualData T c D ∧
  ∃ i, b < i ∧ i < f ∧ ∀ (n : ℕ → ℕ) τ, (∀ j ≥ f, e / 2 < n j / (p : ℚ) ^ j ∧ n j / (p : ℚ) ^ j ≤ e) → T.Tau (2 * b) τ →
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (_ : Module.Finite k R) (γ : Fin T.m → R) (lam : R →ₗ[k] k) (w : Polynomial R) (N j : ℕ), (∀ a, IsNilpotent (γ a)) ∧ T.IsSquareZeroTuple γ ∧ C + 3 * b + 1 < N ∧ f ≤ j ∧
      ∀ v : ℚ → k, (v = fun r => lam (w.sum fun s a => a * ∑ d ∈ Finset.HasAntidiagonal.antidiagonal (N + s), MvPolynomial.aeval γ (τ.coeff d.1) * (DualNodeData.ShiftedDegreeHahnSeries T D γ d.2).coeff r)) →
        v (n j / (p : ℚ) ^ (j + i)) ≠ 0 ∧ ∀ r, v r ≠ 0 → ∃ s : ℕ, n j ≤ s ∧ r = s / (p : ℚ) ^ (j + i)
def ShiftedDegreeIdentityReduction : Prop := AffineHyperplaneProductFirst → AffineHyperplaneProductProperty → ShiftedDegreeFirstProperty
def TestDataNonvanishingOf : Prop := XEx → ShiftedDegreeFirstProperty → ShiftedDegreeSecondProperty → ShiftedDegreeThirdProperty → TestDataNonvanishing

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
