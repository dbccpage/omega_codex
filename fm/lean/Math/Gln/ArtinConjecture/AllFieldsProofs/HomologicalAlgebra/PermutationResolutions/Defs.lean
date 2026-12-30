import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Lemmas

set_option autoImplicit false

namespace ArtinAllFieldsProofs.Dim

open CategoryTheory Limits

noncomputable def permRep {Γ X : Type} [Group Γ] (ρX : Γ →* Equiv.Perm X) :
    Representation ℤ Γ (X →₀ ℤ) where
  toFun g := Finsupp.lmapDomain ℤ ℤ (ρX g)
  map_one' := by
    rw [map_one, Equiv.Perm.coe_one]
    exact Finsupp.lmapDomain_id ℤ ℤ
  map_mul' g h := by
    rw [map_mul, Equiv.Perm.coe_mul]
    exact Finsupp.lmapDomain_comp ℤ ℤ (ρX h) (ρX g)

def ActShift : Prop :=
  ∀ (Γ : Type) [Group Γ] (D b : ℕ) (P : ℕ → Type) [∀ i, AddCommGroup (P i)]
    (ρP : ∀ i : ℕ, Representation ℤ Γ (P i)) (f : ∀ i : ℕ, P (i + 1) →ₗ[ℤ] P i)
    (A : Type) [AddCommGroup A] (ρ : Representation ℤ Γ A) (e : P 0 →ₗ[ℤ] A),
    (∀ (i : ℕ) (g : Γ), (f i).comp (ρP (i + 1) g) = (ρP i g).comp (f i)) →
    (∀ g : Γ, e.comp (ρP 0 g) = (ρ g).comp e) →
    Function.Surjective e → LinearMap.range (f 0) = LinearMap.ker e →
    (∀ i : ℕ, LinearMap.range (f (i + 1)) = LinearMap.ker (f i)) →
    (∀ i : ℕ, D < i → Subsingleton (P i)) →
    (∀ i : ℕ, Vanishes (ρP i) b) →
    Vanishes ρ (b + D)

def ActSum : Prop :=
  ∀ (Γ : Type) [Group Γ] (ι : Type) (F : ι → Rep ℤ Γ) (b : ℕ),
    (∀ (m : ι) (j : ℕ), b < j → IsZero (groupHomology (F m) j)) →
    ∀ j : ℕ, b < j → IsZero (groupHomology (∐ F) j)

def ActOrbit : Prop :=
  ∀ (Γ X A : Type) [Group Γ] [AddCommGroup A] (ρX : Γ →* Equiv.Perm X)
    (ρ : Representation ℤ Γ A) (b : ℕ) (x0 : X), (∀ x : X, ∃ g : Γ, ρX g x0 = x) →
    Vanishes (ρ.comp (stabOf ρX x0).subtype) b → Vanishes ((permRep ρX).tprod ρ) b

def PermutationModuleBound : Prop :=
  ∀ (Γ X A : Type) [Group Γ] [AddCommGroup A] (ρX : Γ →* Equiv.Perm X)
    (ρ : Representation ℤ Γ A) (b : ℕ),
    (∀ x : X, Vanishes (ρ.comp (stabOf ρX x).subtype) b) → Vanishes ((permRep ρX).tprod ρ) b

def PermJoin : Prop := ActSum → ActOrbit → PermutationModuleBound

def ActTensor : Prop :=
  ∀ (M : ℕ → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module.Free ℤ (M i)]
    (d : ∀ i : ℕ, M (i + 1) →ₗ[ℤ] M i) (ε : M 0 →ₗ[ℤ] ℤ)
    (A : Type) [AddCommGroup A],
    Function.Surjective ε → LinearMap.range (d 0) = LinearMap.ker ε →
    (∀ i : ℕ, LinearMap.range (d (i + 1)) = LinearMap.ker (d i)) →
    Function.Surjective (LinearMap.rTensor A ε) ∧
    LinearMap.range (LinearMap.rTensor A (d 0)) = LinearMap.ker (LinearMap.rTensor A ε) ∧
    ∀ i : ℕ, LinearMap.range (LinearMap.rTensor A (d (i + 1))) =
      LinearMap.ker (LinearMap.rTensor A (d i))

def ResolutionDimensionBound : Prop :=
  ∀ (Γ : Type) [Group Γ] (D : ℕ) (P : Subgroup Γ → Prop), HasStabResolution Γ D P →
    ∀ (A : Type) [AddCommGroup A] (ρ : Representation ℤ Γ A) (b0 : ℕ),
      (∀ H : Subgroup Γ, P H → Vanishes (ρ.comp H.subtype) b0) → Vanishes ρ (b0 + D)

def CoreJoin : Prop := ActShift → PermutationModuleBound → ActTensor → ResolutionDimensionBound

def ActRestrict : Prop :=
  ∀ (Γ A : Type) [Group Γ] [AddCommGroup A] (ρ : Representation ℤ Γ A) (H : Subgroup Γ),
    (∀ F : Subgroup Γ, Finite F → Vanishes (ρ.comp F.subtype) 0) →
    ∀ F : Subgroup H, Finite F → Vanishes ((ρ.comp H.subtype).comp F.subtype) 0

def HDJoin : Prop := ResolutionDimensionBound → ActionHD

def FinJoin : Prop := ResolutionDimensionBound → ActRestrict → ActionFin

end ArtinAllFieldsProofs.Dim
