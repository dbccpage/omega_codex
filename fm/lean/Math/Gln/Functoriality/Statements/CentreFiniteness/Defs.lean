import Gln.Functoriality.Statements.CentreFiniteness.AnalyticDefs
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.CapelliTrace
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z
open AutomorphicRepresentation
section alg
variable {B : Type} [Ring B] [Algebra ℂ B] {ι : Type}
def GeneratorSymbolSpan (e : ι → B) : Submodule ℂ (B × MvPolynomial ι ℂ) := Submodule.span ℂ (Set.range fun i => (e i, X i))
def Low (e : ι → B) (d : ℕ) : Submodule ℂ B := ⨆ k, ⨆ _ : k < d, Submodule.span ℂ (Set.range e) ^ k
def HasSymbol₂ (e : ι → B) (d : ℕ) (b : B) (p : MvPolynomial ι ℂ) : Prop := ∃ b', (b', p) ∈ GeneratorSymbolSpan e ^ d ∧ b - b' ∈ Low e d
def Br (e : ι → B) : Prop := ∀ i j, e i * e j - e j * e i ∈ Submodule.span ℂ (Set.range e)
def IsSymbolFaithful (e : ι → B) : Prop := ∀ d b p, (b, p) ∈ GeneratorSymbolSpan e ^ d → b ∈ Low e d → p = 0
end alg
abbrev MatrixTupleIndex (T : Type) (n : ℕ) := T × Fin n × Fin n
variable {T : Type} {n : ℕ}
def unc {B : Type} (E : T → Fin n → Fin n → B) (i : MatrixTupleIndex T n) : B := E i.1 i.2.1 i.2.2
def chp (n : ℕ) (τ : T) (k : ℕ) : MvPolynomial (MatrixTupleIndex T n) ℂ :=
  (-(Matrix.of fun a b : Fin n => (X (τ, a, b) : MvPolynomial (MatrixTupleIndex T n) ℂ))).charpoly.coeff (n - k)
def evalMatrixTuple (p : MvPolynomial (MatrixTupleIndex T n) ℂ) (ξ : T → Matrix (Fin n) (Fin n) ℂ) : ℂ := eval (fun i => ξ i.1 i.2.1 i.2.2) p
def InvAt (p : MvPolynomial (MatrixTupleIndex T n) ℂ) (g : T → GL (Fin n) ℂ) : Prop :=
  ∀ ξ : T → Matrix (Fin n) (Fin n) ℂ, evalMatrixTuple p (fun τ => (g τ).val * ξ τ * (g τ)⁻¹.val) = evalMatrixTuple p ξ
def RealFormZariskiDense : Prop := ∀ (ι : Type) [Fintype ι] (R : Submodule ℝ (ι → ℂ)), Submodule.span ℂ (R : Set (ι → ℂ)) = ⊤ →
  ∀ p : MvPolynomial ι ℂ, (∀ x ∈ R, eval x p = 0) → p = 0
def Z1a : Prop := ∀ (T : Type) [Fintype T] (n : ℕ) (r : MvPolynomial (T × Fin n) ℂ),
  (∀ σ : T → Equiv.Perm (Fin n), rename (fun i => (i.1, σ i.1 i.2)) r = r) →
  r ∈ Algebra.adjoin ℂ {q | ∃ τ k, k ≤ n ∧ q = rename (Prod.mk τ) (esymm (Fin n) ℂ k)}
def Z1c : Prop := ∀ (T : Type) [Fintype T] (n : ℕ) (S : ℕ → Submodule ℂ (MvPolynomial (MatrixTupleIndex T n) ℂ)), 1 ∈ S 0 →
  (∀ i j, ∀ p ∈ S i, ∀ q ∈ S j, p * q ∈ S (i + j)) → (∀ d, ∀ p ∈ S d, p.IsHomogeneous d) →
  (∀ τ k, k ≤ n → chp n τ k ∈ S k) → ∀ d p, p.IsHomogeneous d → (∀ g, InvAt p g) → p ∈ S d
def Z1 : Prop := RealFormZariskiDense → Z1a → Z1c
def Z2c : Prop := ∀ (T : Type) [Fintype T] (n : ℕ) (A : Type) [CommRing A] [Algebra ℝ A] (χ : T → A →ₐ[ℝ] ℂ), Split χ →
  ∀ d (p : MvPolynomial (MatrixTupleIndex T n) ℂ), p.IsHomogeneous d →
    (∀ h : GL (Fin n) A, InvAt p fun τ => GeneralLinearGroup.map (χ τ : A →+* ℂ) h) → ∀ g, InvAt p g
def Z2 : Prop := RealFormZariskiDense → Z2c
def Z3a : Prop := ∀ (B : Type) [Ring B] [Algebra ℂ B] (ι : Type) [Fintype ι] (e : ι → B), Br e →
  ∀ d b, (b, 0) ∈ GeneratorSymbolSpan e ^ d → b ∈ Low e d
def Z3b : Prop := ∀ (R : Type) [CommRing R] [Algebra ℂ R] (ι : Type) (e : ι → Module.End ℂ R) (ε : R →ₐ[ℂ] ℂ),
  (∀ i f g, e i (f * g) = f * e i g + e i f * g) → (∀ ξ : ι → ℂ, ∃ f, ε f = 0 ∧ ∀ i, ε (e i f) = ξ i) → IsSymbolFaithful e
def Z3c : Prop := ∀ (B : Type) [Ring B] [Algebra ℂ B] (T : Type) (n : ℕ) (E : T → Fin n → Fin n → B) τ k, k ≤ n →
  HasSymbol₂ (unc E) k ((Cen.capelliPolynomial (E τ)).coeff (n - k)) (chp n τ k)
def Conj {B A : Type} [Ring B] [Algebra ℂ B] [CommRing A] [Algebra ℝ A] (χ : T → A →ₐ[ℝ] ℂ) (E : T → Fin n → Fin n → B)
    (h : GL (Fin n) A) (r : B) : Prop :=
  ∀ τ a b, r * E τ a b = (∑ c, ∑ d, (χ τ (h.val c a) * χ τ (h⁻¹.val b d)) • E τ c d) * r
def ZAc : Prop := ∀ (B : Type) [Ring B] [Algebra ℂ B] (T : Type) [Fintype T] (n : ℕ) (A : Type) [CommRing A] [Algebra ℝ A]
  (χ : T → A →ₐ[ℝ] ℂ) (E : T → Fin n → Fin n → B) (ρ : GL (Fin n) A →* B), Split χ → (∀ τ, UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations (E τ)) → Br (unc E) →
  IsSymbolFaithful (unc E) → (∀ h, Conj χ E h (ρ h)) → (∀ τ u h, ρ h * RamanujanSelberg.capelliColumnDet (E τ) u = RamanujanSelberg.capelliColumnDet (E τ) u * ρ h) ∧
    ∀ b ∈ Algebra.adjoin ℂ (Set.range (unc E)), (∀ h, ρ h * b = b * ρ h) →
      b ∈ Algebra.adjoin ℂ {c | ∃ τ u, c = RamanujanSelberg.capelliColumnDet (E τ) u}
def AlgebraicCentreImplication : Prop := Z1c → Z2c → Z3a → Z3c → ZAc
def GeneratorsFromRealLieAlgebra : Prop := ∀ (B : Type) [Ring B] [Algebra ℂ B] (T : Type) [Fintype T] (n : ℕ) (A : Type) [CommRing A] [Algebra ℝ A]
  (χ : T → A →ₐ[ℝ] ℂ) (E : T → Fin n → Fin n → B) (L : Matrix (Fin n) (Fin n) A → B), Split χ →
  (∀ Y, L Y = ∑ τ, ∑ a, ∑ b, χ τ (Y a b) • E τ a b) → (∀ Y Y', L Y * L Y' - L Y' * L Y = L (Y * Y' - Y' * Y)) →
  (∀ τ, UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations (E τ)) ∧ Br (unc E) ∧
  (∀ (h : GL (Fin n) A) r, (∀ Y, r * L Y = L (h.val * Y * h⁻¹.val) * r) → Conj χ E h r) ∧
  ∀ τ, ∃ (m : ℕ) (c : Fin m → ℂ) (x : Fin m → A), (∀ τ', ∑ k, c k * χ τ' (x k) = if τ' = τ then 1 else 0) ∧
    ∀ a b, E τ a b = ∑ k, c k • L (single a b (x k))
def CentreFinitenessImplication : Prop := ZAc → GeneratorsFromRealLieAlgebra → Z3b → LieActionEndomorphismExistence → LieDerivCommutatorFormula → ZPc → CentreCheck
end AutomorphicRepComparison.Z
