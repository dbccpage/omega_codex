import Gln.AutomorphicForms.GeneralLinear.Background.ClassicalHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.SphericalZetaIntegral.TamagawaSum

open NumberField Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.ClassicalHecke
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms

def IsUpperTriangularWithDiag {A : Type} [Zero A] {n : ℕ} (X : Matrix (Fin n) (Fin n) A) (c : Fin n → A) : Prop := (∀ a b, b < a → X a b = 0) ∧ ∀ a, X a a = c a
def IsUpperUnipotent {A : Type} [Zero A] [One A] {n : ℕ} (u : Matrix (Fin n) (Fin n) A) : Prop := IsUpperTriangularWithDiag u fun _ => 1
def cst (A : Type) [NatCast A] {n : ℕ} (C : Fin n → Fin n → ℕ) : Matrix (Fin n) (Fin n) A := of fun a b => (C a b : A)
def pl {n : ℕ} (φ : GL (Fin n) ℝ → ℂ) (x : GL (Fin n) ℝ) : ℂ := if 0 < x.val.det then φ x else 0

def St_uni : Prop := ∀ (A : Type) [CommRing A] (n : ℕ) (u : Matrix (Fin n) (Fin n) A), IsUpperUnipotent u → u.det = 1 ∧ (∀ w, IsUpperUnipotent w → IsUpperUnipotent (u * w)) ∧ ∃ w, IsUpperUnipotent w ∧ w * u = 1 ∧ u * w = 1
def HermiteFormTriangularDet : Prop := ∀ (n m : ℕ) (C : Fin n → Fin n → ℕ), C ∈ HermiteNormalForms n m → (∀ (A : Type) [CommRing A], IsUpperTriangularWithDiag (cst A C) (fun a => (C a a : A)) ∧ (cst A C).det = (m : A)) ∧
  (m ≠ 0 → (realGLOfMatrix C).val = cst ℝ C ∧ ∀ a, 0 < C a a ∧ C a a ∣ m)
def St_red : Prop := ∀ (n : ℕ) (A : Type) [CommRing A] (c : Fin n → ℕ) (X : Matrix (Fin n) (Fin n) A), (∀ b, 0 < c b) → IsUpperTriangularWithDiag X (fun a => (c a : A)) → (∀ b (r : A), ∃ t : ℕ, t < c b ∧ (c b : A) ∣ r - t) →
  ∃ (u : Matrix (Fin n) (Fin n) A) (C : Fin n → Fin n → ℕ), IsUpperUnipotent u ∧ C ∈ HermiteNormalForms n (∏ a, c a) ∧ (∀ a, C a a = c a) ∧ u * X = cst A C
def HermiteNormalFormUniqueness : Prop := ∀ (n m : ℕ) (A : Type) [CommRing A] [IsDomain A] [CharZero A] (C D : Fin n → Fin n → ℕ) (X : Matrix (Fin n) (Fin n) A), m ≠ 0 → (∀ (c : ℕ) (t : ℤ), c ∣ m → (c : A) ∣ (t : A) → (c : ℤ) ∣ t) →
  C ∈ HermiteNormalForms n m → D ∈ HermiteNormalForms n m → X * cst A C = cst A D → C = D ∧ X = 1
def HermiteCoprimeFactorisation : Prop := ∀ (n m m' : ℕ) (D : Fin n → Fin n → ℕ), m ≠ 0 → m' ≠ 0 → m.Coprime m' → D ∈ HermiteNormalForms n (m * m') → ∃ C ∈ HermiteNormalForms n m, ∃ C' ∈ HermiteNormalForms n m', ∃ u : Matrix (Fin n) (Fin n) ℤ, IsUpperUnipotent u ∧ u * cst ℤ C * cst ℤ C' = cst ℤ D
def HermiteCoprimeBijection : Prop := ∀ (n m m' : ℕ), m ≠ 0 → m' ≠ 0 → m.Coprime m' → ∃ F : (Fin n → Fin n → ℕ) × (Fin n → Fin n → ℕ) → Fin n → Fin n → ℕ, Set.BijOn F (HermiteNormalForms n m ×ˢ HermiteNormalForms n m' : Finset _) (HermiteNormalForms n (m * m')) ∧
  ∀ x ∈ HermiteNormalForms n m ×ˢ HermiteNormalForms n m', (∀ a, F x a a = x.1 a a * x.2 a a) ∧ ∃ u : Matrix (Fin n) (Fin n) ℤ, IsUpperUnipotent u ∧ u * cst ℤ x.1 * cst ℤ x.2 = cst ℤ (F x)
def HeckeCoprimeMultiplicative : Prop := ∀ (n N : ℕ) (χ : DirichletCharacter ℂ N) (m m' : ℕ) (ψ : GL (Fin (n + 1)) ℝ → ℂ), m ≠ 0 → m' ≠ 0 → m.Coprime m' → (∀ γ : SpecialLinearGroup (Fin (n + 1)) ℤ, IsUpperUnipotent γ.val → ∀ g, ψ (integralToRealGL γ * g) = ψ g) →
  Tm χ (m * m') ψ = Tm χ m' (Tm χ m ψ)
def HeckeOperatorLinear : Prop := ∀ (n N : ℕ) (χ : DirichletCharacter ℂ N) (m : ℕ), (∀ (a : ℂ) (ψ ψ' : GL (Fin (n + 1)) ℝ → ℂ), Tm χ m (a • ψ + ψ') = a • Tm χ m ψ + Tm χ m ψ') ∧ (m ≠ 0 → ∀ ψ : GL (Fin (n + 1)) ℝ → ℂ, Tm χ m (pl ψ) = pl (Tm χ m ψ))
def CompleteHomogeneousGeneratingSeries : Prop := ∀ b : Multiset ℂ, IsInverseEulerSeries (fun k => SphericalZetaIntegral.hZ b k) b
def HeckeSeriesCoefficientBound : Prop := (∀ (c c' : ℕ → ℂ) b, IsInverseEulerSeries c b → IsInverseEulerSeries c' b → c = c') ∧ (∀ (c : ℕ → ℂ) b (w : ℂ), IsInverseEulerSeries c b → IsInverseEulerSeries (fun k => w ^ k * c k) (b.map fun z => w * z)) ∧
  (∀ (p k : ℕ) (Q : ℝ) (c : ℕ → ℂ) (b : Multiset ℂ), p.Prime → 0 ≤ Q → IsInverseEulerSeries c b → (∀ z ∈ b, ‖z‖ ≤ Q) → ‖c k‖ ≤ dn b.card (p ^ k) * Q ^ k) ∧
  ∀ n : ℕ, dn n 1 = 1 ∧ ∀ m m' : ℕ, m.Coprime m' → dn n (m * m') = dn n m * dn n m'
def St_pick : Prop := ∀ (V A ι : Type) [AddCommGroup V] [Module ℂ V] (T : ι → V →ₗ[ℂ] V) (y : A → V) (μ : A → ι → ℂ), (∀ a i, T i (y a) = μ a i • y a) → ∀ x ∈ Submodule.span ℂ (Set.range y), x ≠ 0 →
  ∃ a, y a ≠ 0 ∧ ∀ i c, T i x = c • x → c = μ a i

end GeneralLinearForms.ClassicalHecke
