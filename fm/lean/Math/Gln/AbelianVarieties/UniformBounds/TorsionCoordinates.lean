import Gln.AbelianVarieties.UniformBounds.Statement
import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds
open AbelianTheorem CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open SiegelZilberPink (SymplecticIndex)
open SiegelZilberPink.MumfordTateComplexityBound (Fld)
open Fintype (card)

abbrev GroupSchemeOver (F : Type) [Field F] := Grp (CategoryTheory.Over (Spec (.of F)))
abbrev Pts {F : Type} [Field F] (i : F →+* Algebraic) (G : GroupSchemeOver F) : Type := CategoryTheory.Over.mk (specMap i) ⟶ G.X
abbrev TorsionCoordinateSystem (α C : Type) [Group C] : Type := ∀ n : ℕ+, Multiplicative (α → ZMod n) →* C
abbrev Gal (K : Ground) : Type := Algebraic ≃ₐ[K] Algebraic
def Tors {α C : Type} [Group C] (t : TorsionCoordinateSystem α C) : Prop :=
  ∀ n, Function.Injective (t n) ∧ ∀ P, P ∈ (t n).range ↔ P ^ (n : ℕ) = 1

section
variable {F α κ : Type} [Field F] {i : F →+* Algebraic} {G H : GroupSchemeOver F} [Fintype α] [DecidableEq α] [Fintype κ]
  (t : TorsionCoordinateSystem α (Pts i G)) (t' : TorsionCoordinateSystem κ (Pts i H))
def Mx (f : G ⟶ H) (a : Matrix κ α ℤ) : Prop :=
  ∀ n p, t n (ofAdd p) ≫ f.hom.hom = t' n (ofAdd (zc (ZMod n) a *ᵥ p))
structure Dual (U : AddSubgroup (Matrix κ α ℤ)) : Prop where
  mat : ∀ f, ∃ a ∈ U, Mx t t' f a ∧ ∀ δ, Inj a δ → ∀ P ∈ kernel i f, P ^ δ = 1
  mor : ∀ a ∈ U, ∃ f, Mx t t' f a
  ext : ∀ f f' a, Mx t t' f a → Mx t t' f' a → f = f'
  add : ∀ f f' : G ⟶ H, ∃ f'' : G ⟶ H, f''.hom.hom = f.hom.hom * f'.hom.hom
end

variable {K : Ground}
structure Fr (A : AbelianVariety K) (g : ℕ) where
  L : Sys (Gal K) (SymplecticIndex g)
  t : TorsionCoordinateSystem (SymplecticIndex g) (Geo A)
  tors : Tors t
  law : ∀ s n p, act s (t n (ofAdd p)) = t n (ofAdd (rd n (L.ρ s) *ᵥ p))
variable {A : AbelianVariety K} {g : ℕ}
def IsUp (u : Geo A ≃* Pts (RingHom.id _) (bar A)) : Prop := ∀ P, (u P).left ≫ Limits.pullback.fst _ _ = P.left
def Fr.up (Φ : Fr A g) (u : Geo A ≃* Pts (RingHom.id _) (bar A)) : TorsionCoordinateSystem (SymplecticIndex g) (Pts (RingHom.id _) (bar A)) :=
  fun n => u.toMonoidHom.comp (Φ.t n)
def Res (e : Algebraic →+* ℂ) {k : Fld} (r : FixingAutomorphisms k →* Gal K) : Prop := ∀ σ x, e (r σ x) = σ.1 (e x)
def Var (P : ∀ {K : Ground} [NumberField K], AbelianVariety K → AbelianVariety K → Prop) : Prop :=
  ∀ (K : Ground) [NumberField K] (A B : AbelianVariety K), P A B

def GeometricPointsBaseChange : Prop := Var fun A _ => ∃ u, IsUp (A := A) u
def GaloisRestrictionExistence : Prop := ∀ (K : Ground) (e : Algebraic →+* ℂ) (k : Fld), (∀ x : K, e x ∈ k) → ∃ r : FixingAutomorphisms k →* Gal K, Res e r
def TorsionEndomorphismTransfer : Prop := ∀ (F α : Type) [Field F] [Fintype α] [DecidableEq α] (i : F →+* Algebraic) (G : GroupSchemeOver F) (t : TorsionCoordinateSystem α (Pts i G))
  U (v : GL α ℤ) (O : Subring (Matrix α α ℤ)), Tors t → Dual t t U → (∀ a, a ∈ O ↔ v.1 * a * v⁻¹.1 ∈ U) → IsEnd G O
def TorsionPointsInKernel : Prop := ∀ (F α κ : Type) [Field F] [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] (i : F →+* Algebraic)
  (G H : GroupSchemeOver F) (t : TorsionCoordinateSystem α (Pts i G)) (t' : TorsionCoordinateSystem κ (Pts i H)) U X Y, Tors t → Tors t' → Dual t t' U → X ^ card α ≤ Y →
    ((∃ a ∈ U, ∃ δ, Inj a δ) → ∃ a ∈ U, ∃ δ ≤ X, Inj a δ) → Near i G H Y
def TateTorsionTransfer : Prop := Var fun A B => ∀ g g' (Φ : Fr A g) (Φ' : Fr B g') X,
  (Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤) → HasTatePropertyBound Φ.L Φ'.L X → Tate X A B) ∧
    (Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤) → Img Φ.L X → Image X A)
def TorsionSubgroupTransfer : Prop := Var fun A _ => ∀ g (Φ : Fr A g) X,
  Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤) → Sub Φ.L X → HasPrimeProjectors Φ.L X → Subgroups X A
def TorsionCMTransfer : Prop := Var fun {K} _ A _ => ∀ e g (Φ : Fr A g) (k : Fld) (r : FixingAutomorphisms k →* Gal K) c X Y, Res e r → IsBar c →
  X ^ card (SymplecticIndex g) ≤ Y → Tor (Φ.L.comap r) c X → TorsionOverCMCompositum Y A
def TorsionFixedPointOfPrimeGroup : Prop := Var fun A _ => ∀ (_ : Fr A A.dimension) X, TorsionOverCMCompositum X A → Constrained X A

end AbelianUniformBounds
