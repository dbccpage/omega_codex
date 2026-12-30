import Mathlib

set_option autoImplicit false

namespace ArtinAllFieldsProofs.Dim

open CategoryTheory Limits Matrix

def Vanishes {Γ A : Type} [Group Γ] [AddCommGroup A] (ρ : Representation ℤ Γ A) (b : ℕ) : Prop :=
  ∀ i > b, IsZero (groupHomology (.of ρ) i)

def HomologicalDimensionLEOnAcyclic (Γ : Type) [Group Γ] (b : ℕ) : Prop :=
  ∀ (A : Type) [AddCommGroup A] (ρ : Representation ℤ Γ A),
    (∀ F : Subgroup Γ, Finite F → Vanishes (ρ.comp F.subtype) 0) → Vanishes ρ b

def HomologicalDimensionLE (Γ : Type) [Group Γ] (b : ℕ) : Prop :=
  ∀ (A : Type) [AddCommGroup A] (ρ : Representation ℤ Γ A), Vanishes ρ b

def stabOf {Γ X : Type} [Group Γ] (ρ : Γ →* Equiv.Perm X) (x : X) : Subgroup Γ where
  carrier := {g | ρ g x = x}
  mul_mem' {a b} ha hb := by
    have ha' : ρ a x = x := ha
    have hb' : ρ b x = x := hb
    change ρ (a * b) x = x
    rw [map_mul, Equiv.Perm.mul_apply, hb', ha']
  one_mem' := by
    change ρ 1 x = x
    simp
  inv_mem' {a} ha := by
    have ha' : ρ a x = x := ha
    change ρ a⁻¹ x = x
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq]
    exact ha'.symm

def HasStabResolution (Γ : Type) [Group Γ] (D : ℕ) (P : Subgroup Γ → Prop) : Prop :=
  ∃ (X : ℕ → Type) (ρ : ∀ i : ℕ, Γ →* Equiv.Perm (X i)),
    (∀ (i : ℕ) (x : X i), P (stabOf (ρ i) x)) ∧
    (∀ i : ℕ, D < i → IsEmpty (X i)) ∧
    ∃ (d : ∀ i : ℕ, (X (i + 1) →₀ ℤ) →ₗ[ℤ] (X i →₀ ℤ)) (ε : (X 0 →₀ ℤ) →ₗ[ℤ] ℤ),
      (∀ (i : ℕ) (g : Γ) (c : X (i + 1) →₀ ℤ),
        d i (Finsupp.mapDomain (ρ (i + 1) g) c) = Finsupp.mapDomain (ρ i g) (d i c)) ∧
      (∀ (g : Γ) (c : X 0 →₀ ℤ), ε (Finsupp.mapDomain (ρ 0 g) c) = ε c) ∧
      Function.Surjective ε ∧
      LinearMap.range (d 0) = LinearMap.ker ε ∧
      ∀ i : ℕ, LinearMap.range (d (i + 1)) = LinearMap.ker (d i)

def Gamma3 (N : ℕ) : Subgroup (GL (Fin N) ℤ) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3))).ker

end ArtinAllFieldsProofs.Dim
