import Gln.AutomorphicForms.GeneralLinear.Background.ClassicalMaassForms
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.CapelliOperator

open NumberField Complex RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.ClassicalMaassForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalForms

def pl {n : ℕ} (φ : GL (Fin n) ℝ → ℂ) (x : GL (Fin n) ℝ) : ℂ := if 0 < x.val.det then φ x else 0
abbrev GeneralLinearMatrices (ι : Type) [Fintype ι] (R : Type) [CommRing R] : Type := GL ι R
abbrev GeneralLinearMatrices.mat {ι : Type} [Fintype ι] {R : Type} [CommRing R] (L : GeneralLinearMatrices ι R) : Matrix ι ι R := L.val
def IsInMaximalParabolic {n : ℕ} (i : ℕ) (p : GL (Fin n) ℚ) : Prop := ∀ a b : Fin n, b.val < i → i ≤ a.val → p.val a b = 0

def St_pos : Prop := ∀ (n : ℕ) (φ : GL (Fin n) ℝ → ℂ), (∀ w, wd w (pl φ) = pl (wd w φ)) ∧ (IsSmoothOnRealGroup φ → IsSmoothOnRealGroup (pl φ))
def InfinitesimalCharacterAlongIff : Prop := ∀ (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) ℝ →* H) (Φ : H → ℂ) (l : Multiset ℂ),
  InfAt j Φ l ↔ ∀ g, InfAt (MonoidHom.id _) (fun h => Φ (g * j h)) l
def InfinitesimalCharacterSubspace : Prop := ∀ (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) ℝ →* H) (l : Multiset ℂ), l.card = n → ∃ P : Submodule ℂ (H → ℂ),
  (∀ Φ, Φ ∈ P ↔ InfAt j Φ l) ∧ ∀ Φ ∈ P, ∀ y, (fun g => Φ (y * g)) ∈ P ∧ ((∀ x, Commute y (j x)) → (fun g => Φ (g * y)) ∈ P)
def PositiveDetKeepsInfinitesimalChar : Prop := ∀ (n : ℕ) (φ : GL (Fin n) ℝ → ℂ) l, InfAt (MonoidHom.id _) φ l → InfAt (MonoidHom.id _) (pl φ) l
def InfinitesimalCharacterSumZero : Prop := ∀ (n : ℕ) (φ : GL (Fin n) ℝ → ℂ) l, InfAt (MonoidHom.id _) φ l → φ ≠ 0 →
  (∀ (g o : GL (Fin n) ℝ) (t : ℝ), 0 < t → o.val = t • 1 → φ (g * o) = φ g) → l.sum = 0
def RationalParabolicDecomposition : Prop := ∀ (n : ℕ) (γ : GL (Fin n) ℚ) (i : ℕ), 0 < n → i ≤ n → ∃ (σ : SpecialLinearGroup (Fin n) ℤ) (p : GL (Fin n) ℚ),
  γ = SpecialLinearGroup.mapGL ℚ σ * p ∧ IsInMaximalParabolic i p
def ParabolicConjugationOnRadical : Prop := ∀ (n i : ℕ) (p : GL (Fin n) ℚ), IsInMaximalParabolic i p → ∃ L : GeneralLinearMatrices (Blk n i) ℚ, ∀ (A : Type) [CommRing A] [Algebra ℚ A] (x : Blk n i → A),
  GeneralLinearGroup.map (algebraMap ℚ A) p * uni x * (GeneralLinearGroup.map (algebraMap ℚ A) p)⁻¹ = uni (L.mat.map (algebraMap ℚ A) *ᵥ x)
def AnisotropicHermitianFiniteDim : Prop := ∀ (E : Type) [AddCommGroup E] [Module ℂ E] (b : E → E → ℂ) (N₀ : ℕ), (∀ x y z, b (x + y) z = b x z + b y z) → (∀ (c : ℂ) x z, b (c • x) z = c * b x z) →
  (∀ x y, b y x = conj (b x y)) → (∀ x, b x x = 0 → x = 0) →
  (∀ s : Finset E, (∀ x ∈ s, x ≠ 0) → (∀ x ∈ s, ∀ y ∈ s, x ≠ y → b x y = 0) → s.card ≤ N₀) → FiniteDimensional ℂ E

end GeneralLinearForms.ClassicalMaassForms
