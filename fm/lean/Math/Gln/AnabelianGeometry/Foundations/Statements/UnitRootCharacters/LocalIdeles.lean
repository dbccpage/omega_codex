import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.QuadraticMapFibres
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.NormalisedSums

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def idZ (Z : Finset (B.HPlace ka K)) (x : B.HPlace ka K → Kˣ) : Ide ka K := ⟨fun w => if w ∈ Z then x w else 1, Z.finite_toSet.subset fun w hw => by
  by_contra h
  simp only [Finset.mem_coe] at h
  exact hw (by simp [h])⟩
def unitIdeleRepresentative (Z : Finset (B.HPlace ka K)) (a : ℕ) (u : UnitIdelesOneModDivisor (0 : B.HDiv ka K) ⧸ (UnitIdelesOneModDivisor (a • fD Z)).subgroupOf (UnitIdelesOneModDivisor 0)) : Ide ka K := idZ Z (u.out : UnitIdelesOneModDivisor (0 : B.HDiv ka K)).1.1
def RaySubgroupOfDivisor (f : B.HDiv ka K) : Subgroup (Ide ka K) := Subgroup.closure {h : Ide ka K | ∃ a : Kˣ, ∀ v, (h : B.HPlace ka K → Kˣ) v = a} ⊔ UnitIdelesOneModDivisor f
def TwistedUnitQuotientSum (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (a : ℕ) (M : B.HDiv ka K) (c : Ide ka K →* (EllAdicAlgClosure l)ˣ) (x : Ide ka K) : EllAdicAlgClosure l :=
  ∑ᶠ u : UnitIdelesOneModDivisor (0 : B.HDiv ka K) ⧸ (UnitIdelesOneModDivisor (a • fD Z)).subgroupOf (UnitIdelesOneModDivisor 0), (c (unitIdeleRepresentative Z a u) : EllAdicAlgClosure l) * ideleBallFunction d (M + a • fD Z) (x * unitIdeleRepresentative Z a u)
def NormalizedTwistedDivisorSum (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (c : Ide ka K →* (EllAdicAlgClosure l)ˣ) (D : B.HDiv ka K) (ξ : B.HPlace ka K → K) : EllAdicAlgClosure l :=
  (Nat.card ka : EllAdicAlgClosure l) ^ (-(2 * d.g - 2 - D.deg)) * ∑ᶠ (s : Kˣ) (_ : (s : K) ∈ B.LSp (d.K0 - D)),
    d.la (dvF ka (s : K) + d.K0 - D) * ((c (idZ Z fun v => s * d.pi v ^ (-(D v))))⁻¹ : (EllAdicAlgClosure l)ˣ) * d.ψ (d.om ((s : K) • ξ))
def PEq (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (a : ℕ) (c : Ide ka K →* (EllAdicAlgClosure l)ˣ) (ga : Matrix (Fin 2) (Fin 2) K) : Prop := ∀ D D' ξ ξ' (e : B.HPlace ka K → Kˣ),
  ξ ∈ PadicSections.K.RepartitionSpace ka K → ξ' ∈ PadicSections.K.RepartitionSpace ka K → RelZ d Z (2 * a) ga D ξ D' ξ' →
  (∀ z ∈ Z, (ballTriangularMatrixInv d D' ξ' z * ga * ballTriangularMatrix d D ξ z) 0 0 = e z * (ballTriangularMatrixInv d D' ξ' z * ga * ballTriangularMatrix d D ξ z) 1 1) → NormalizedTwistedDivisorSum d Z c D ξ = ((c (idZ Z e))⁻¹ : (EllAdicAlgClosure l)ˣ) * NormalizedTwistedDivisorSum d Z c D' ξ'
def WzP (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (a : ℕ) (c : Ide ka K →* (EllAdicAlgClosure l)ˣ) : Prop := ∀ (M : B.HDiv ka K) x, 0 ≤ M → (∀ V, M V ≤ 1) →
  (∀ V ∈ insert d.x0 Z, M V = 0) → TwistedUnitQuotientSum d Z a M c x = TwistedUnitQuotientSum d Z a M c⁻¹ x⁻¹
def Z1D : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → EllAdicAlgClosure l), OkZ d Z t → ∀ f ch (T : Finset (B.HPlace ka K)) (j : ℤ), PrD f ch → f ≠ 0 → Disjoint T f.support →
  gradedCharacterSum (RaySubgroupOfDivisor (f + fD T)) (fun x => (ideleDivisor₂ x).deg) ch (ideleBallFunction d (f + fD T)) j = (Nat.card ka : EllAdicAlgClosure l) ^ (-(j + (2 * d.g - 2 + f.deg + (fD T).deg))) *
    (ch (piE d.pi (-fD T)) : EllAdicAlgClosure l) * GsD d.ψ d.om d.pi d.K0 ch f * weightedDivisorSum d.pi d.la ch f.support T (j + (2 * d.g - 2 + f.deg + (fD T).deg))
def Sep2 : Prop := ∀ (R : Type) [Field R] [IsAlgClosed R] [CharZero R] (Γ : Type) [CommGroup Γ] (H : Subgroup Γ) (dg : Γ → ℤ) (t : Γ) (f₁ f₂ : Γ → R),
  (∀ g h, dg (g * h) = dg g + dg h) → dg t = 1 → (∀ h ∈ H, dg h = 0) → (∀ g, ∀ h ∈ H, f₁ (g * h) = f₁ g ∧ f₂ (g * h) = f₂ g) → Finite (Γ ⧸ (H ⊔ Subgroup.zpowers t)) →
  (∀ ch : Γ →* Rˣ, (∀ h ∈ H, ch h = 1) → ch t = 1 → ∀ j, gradedCharacterSum H dg ch f₁ j = gradedCharacterSum H dg ch⁻¹ f₂ (-j)) → ∀ g, f₁ g = f₂ g⁻¹
def LocalIdelesFirstProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → EllAdicAlgClosure l), OkZ d Z t → ∀ L a (c : Ide ka K →* (EllAdicAlgClosure l)ˣ), IsLevelOfConductorExponent L a → (∀ v, v ∈ L.Zs K ↔ ∃ x ∈ Z, x.1 = v) → L.H Z c →
  @LevelLFunctionRoots.SatisfiesFunctionalEquation L _ _ _ _ _ l _ d.g d.K0 d.om d.ψ d.pi d.x0 d.la → WzP d Z a c
def LocalIdelesGaussSumProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → EllAdicAlgClosure l), OkZ d Z t → ∀ (a : ℕ) c, 1 ≤ a → PrD (a • fD Z) c → ∃ G G' : EllAdicAlgClosure l, G ≠ 0 ∧ G' ≠ 0 ∧ ∀ D ξ (y : Ide ka K) Dy, IsIdDiv y Dy → (∀ z ∈ Z, Dy z = -D z - a) →
  (∑ᶠ u : UnitIdelesOneModDivisor (0 : B.HDiv ka K) ⧸ (UnitIdelesOneModDivisor (a • fD Z)).subgroupOf (UnitIdelesOneModDivisor 0), (c (unitIdeleRepresentative Z a u) : EllAdicAlgClosure l) * WhittakerSum d D (ξ + onF Z (y * unitIdeleRepresentative Z a u))) = G * ((c (idZ Z fun v => y.1 v * d.pi v ^ D v))⁻¹ : (EllAdicAlgClosure l)ˣ) * NormalizedTwistedDivisorSum d Z c D ξ ∧
  (∑ᶠ u : UnitIdelesOneModDivisor (0 : B.HDiv ka K) ⧸ (UnitIdelesOneModDivisor (a • fD Z)).subgroupOf (UnitIdelesOneModDivisor 0), (c⁻¹ (unitIdeleRepresentative Z a u) : EllAdicAlgClosure l) * NormalizedTwistedDivisorSum d Z c D (ξ + onF Z (y * unitIdeleRepresentative Z a u))) = G' * (c (idZ Z fun v => y.1 v * d.pi v ^ D v) : EllAdicAlgClosure l) * WhittakerSum d D ξ
def PTri : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → EllAdicAlgClosure l), OkZ d Z t → ∀ a c ga, ga.det ≠ 0 → ga 1 0 = 0 → PEq d Z a c ga
def PInv : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → EllAdicAlgClosure l), OkZ d Z t → ∀ (a : ℕ) c, 1 ≤ a → PrD (a • fD Z) c → WzP d Z a c → ∀ ga, ga.det ≠ 0 → PEq d Z a c ga
def Adg (g : B.HPlace ka K → Matrix (Fin 2) (Fin 2) K) : Prop := (∀ V, (g V).det ≠ 0) ∧ {V | ¬ IsIntegralUnitDetAtPlace V (g V)}.Finite
def IsIntegralMatrixWithDetDivisor (Z : Finset (B.HPlace ka K)) (E₀ : B.HDiv ka K) (γ : B.HPlace ka K → Matrix (Fin 2) (Fin 2) K) : Prop := (∀ V i j, γ V i j ∈ V.1) ∧ (∀ z ∈ Z, γ z = 1) ∧
  ∀ V t, B.IsUnif V t → V.1.valuation (γ V).det = V.1.valuation t ^ E₀ V
def IsPhi (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (n : ℕ) (Φ : (B.HPlace ka K → Matrix (Fin 2) (Fin 2) K) → EllAdicAlgClosure l) : Prop :=
  (∀ D, ∀ ξ ∈ PadicSections.K.RepartitionSpace ka K, Φ (ballTriangularMatrix d D ξ) = WhittakerSum d D ξ) ∧ ∀ g, Adg g → (∀ ga : Matrix (Fin 2) (Fin 2) K, ga.det ≠ 0 → Φ (fun V => ga * g V) = Φ g) ∧
    (∀ c : Ide ka K, Φ (fun V => ideleComponentFamily c V • g V) = Φ g) ∧ (∀ k, (∀ V, IsIntegralUnitDetAtPlace V (k V) ∧ (V ∈ Z → Og V (k V 1 0) n)) → Φ (g * k) = Φ g) ∧
    (∃ D, ∃ ξ ∈ PadicSections.K.RepartitionSpace ka K, Φ g = WhittakerSum d D ξ ∧ ∃ ga : Matrix (Fin 2) (Fin 2) K, ga.det ≠ 0 ∧ ∀ V, ∃ c : Kˣ, IsIntegralUnitDetAtPlace V ((c : K) • (ballTriangularMatrixInv d D ξ V * ga * g V))) ∧
    ∀ E₀ (R : Finset (B.HPlace ka K → Matrix (Fin 2) (Fin 2) K)), 0 ≤ E₀ → (∀ z ∈ Z, E₀ z = 0) → (∀ γ ∈ R, IsIntegralMatrixWithDetDivisor Z E₀ γ) →
      (∀ γ, IsIntegralMatrixWithDetDivisor Z E₀ γ → ∃! ρ, ρ ∈ R ∧ ∃ k, (∀ V, IsIntegralUnitDetAtPlace V (k V)) ∧ γ = ρ * k) → d.la E₀ * Φ g = ∑ γ ∈ R, Φ (g * γ)
def PhiL : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → EllAdicAlgClosure l), OkZ d Z t → ∀ n, InvZ d Z n → ∃ Φ, IsPhi d Z n Φ
def LocalIdelesFirstPropertyOf : Prop := LevelCharacterConductor → Z1D → Sep2 → LocalIdelesFirstProperty
def PTOf : Prop := GaussSumProductFormula → LocalIdelesGaussSumProperty
def PInvOf : Prop := LocalIdelesGaussSumProperty → PTri → PInv
def LocalIdelesFirstImplication : Prop := LevelCharacterConductor → LocalIdelesFirstProperty → LocalIdelesGaussSumProperty → PInv → H2
def PhiLOf : Prop := WhittakerDataHeckeProperty → PhiL
def LocalIdelesSecondImplication : Prop := PhiL → WhittakerDataThirdProperty
def QuadraticFibreDegreeBoundImplication : Prop := PhiL → QuadraticMapFibreCount → QuadraticFibreDegreeBound

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
