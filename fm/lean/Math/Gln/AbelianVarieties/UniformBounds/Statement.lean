import Gln.AbelianVarieties.UniformBounds.Basic
import Gln.AbelianVarieties.EffectiveTheta.Variety.Defs

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds
open AbelianTheorem CategoryTheory AlgebraicGeometry MonObj NumberField Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev DoubledSquareMatrix₂ (g : ℕ) (R : Type) := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R

section
variable {F : Type} [Field F] (i : F →+* Algebraic) (G H : Grp (Over (Spec (.of F))))

def IsEnd (R : Type) [Ring R] : Prop := ∃ φ : R ≃ (G ⟶ G), ∀ a b,
  φ (a * b) = φ b ≫ φ a ∧ (φ (a + b)).hom.hom = (φ a).hom.hom * (φ b).hom.hom

variable {G H} in
def kernel (f : G ⟶ H) : Set (Over.mk (specMap i) ⟶ G.X) := {P | P ≫ f.hom.hom = 1}

def Near (X : ℕ) : Prop := (∃ f : G ⟶ H, (kernel i f).Finite) → ∃ f : G ⟶ H, (kernel i f).encard ≤ X
end

variable {K : Ground} (X : ℕ) (A B : AbelianVariety K)

abbrev bar : Grp (Over (Spec (.of Algebraic))) := (Over.pullback (specMap (algebraMap K Algebraic))).mapGrp.obj A.toGrp

abbrev Geo : Type := A.Point (algebraMap K Algebraic)

variable {A} in
def act (s : Algebraic ≃ₐ[K] Algebraic) (P : Geo A) : Geo A :=
  (Over.homMk (specMap (s : Algebraic →+* Algebraic)) (by
    simp only [Over.mk_hom, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)) :
    Over.mk (specMap (algebraMap K Algebraic)) ⟶ Over.mk (specMap (algebraMap K Algebraic))) ≫ P

variable {A B} in
def OnTorsion (n : ℕ) (φ : Geo A → Geo B) : Prop := ∀ P Q, P ^ n = 1 → Q ^ n = 1 → φ (P * Q) = φ P * φ Q

def IsCM (x : Algebraic) : Prop := ∃ y, ∀ e : Algebraic →+* ℂ, e y = starRingEnd ℂ (e x)

def IsogenyBounds : Prop := Near (algebraMap K Algebraic) A.toGrp B.toGrp X ∧ Near (RingHom.id _) (bar A) (bar B) X

def Tate : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ n ≠ 0, ∀ φ : Geo A → Geo B, OnTorsion n φ →
  (∀ s P, P ^ n = 1 → φ (act s P) = act s (φ P)) →
    ∃ f : A.toGrp ⟶ B.toGrp, ∀ P : Geo A, P ^ n = 1 → P ≫ f.hom.hom = φ P ^ N

def Subgroups : Prop := ∀ n ≠ 0, ∀ H : Subgroup (Geo A), (∀ P ∈ H, P ^ n = 1 ∧ ∀ s, act s P ∈ H) →
  ∃ (N : ℕ) (u : A.toGrp ⟶ A.toGrp), 0 < N ∧ N ≤ X ∧ (∀ P : Geo A, P ^ n = 1 → P ≫ u.hom.hom ∈ H) ∧
    (∀ P ∈ H, ∃ Q : Geo A, Q ^ n = 1 ∧ Q ≫ u.hom.hom = P ^ N) ∧ (n.Prime → X < n → ∀ P ∈ H, P ≫ u.hom.hom = P)

def Image : Prop := ∀ n ≠ 0, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ φ : Geo A → Geo A, OnTorsion n φ →
  (∀ (u : A.toGrp ⟶ A.toGrp) (P : Geo A), P ^ n = 1 → φ (P ≫ u.hom.hom) = φ P ≫ u.hom.hom) →
    ∃ l : List (Algebraic ≃ₐ[K] Algebraic), ∀ P, P ^ n = 1 → φ P ^ N = (l.map (act · P)).prod

def TorsionOverCMCompositum : Prop :=
  {P : Geo A | IsOfFinOrder P ∧ ∀ s, (∀ x, IsCM x → s x = x) → act s P = P}.encard ≤ X ∧
    {P : A.Point (RingHom.id K) | IsOfFinOrder P}.encard ≤ X

def Constrained : Prop := A.dimension ≠ 0 → ∀ l : ℕ, l.Prime →
  (∀ s : Algebraic ≃ₐ[K] Algebraic, (∀ ζ, IsOfFinOrder ζ → s ζ = ζ) →
    ∃ k, ∀ P : Geo A, P ^ l = 1 → act (s ^ l ^ k) P = P) → l ≤ X

def ColemanConjecture : Prop := ∀ g d, ∃ S : Finset (Subring (DoubledSquareMatrix₂ g ℤ)), S.card ≤ bound g d ∧ (∀ R ∈ S, Order (bound g d) R) ∧
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K), finrank ℚ K ≤ d → A.dimension = g →
    (∃ R ∈ S, IsEnd (bar A) R) ∧ ∃ R ∈ S, IsEnd A.toGrp R

def MumfordTate : Prop := ∀ g d, ∃ S : Finset (LieSubalgebra ℚ (DoubledSquareMatrix₂ g ℚ) × DoubledSquareMatrix₂ g ℤ), S.card ≤ bound g d ∧
  (∀ x ∈ S, Datum (bound g d) x) ∧
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K), finrank ℚ K ≤ d → A.dimension = g → ∀ σ,
    (∃ Λ, A.IsPeriods σ Λ) ∧ ∀ Λ, A.IsPeriods σ Λ → ∃ P j E, IsBasis Λ P j ∧ Riemann j E ∧ (hodge j, E) ∈ S

def Galois : Prop := ∀ g d (K : Ground) [NumberField K] (A B : AbelianVariety K), finrank ℚ K ≤ d → A.dimension ≤ g →
  B.dimension ≤ g → IsogenyBounds (bound g d) A B ∧ Tate (bound g d) A B ∧ Subgroups (bound g d) A ∧ Image (bound g d) A ∧
    TorsionOverCMCompositum (bound g d) A ∧ Constrained (bound g d) A

def Words : Prop := (∀ ζ, IsOfFinOrder ζ → IsCM ζ) ∧ ∀ (F : Ground) [NumberField F],
  IsTotallyReal F ∨ IsCMField F → ∀ x ∈ F, IsCM x

end AbelianUniformBounds
