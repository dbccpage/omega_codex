import Mathlib
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder
namespace ArtinSoluble.Z.K

def cob {I A : Type*} [AddCommGroup A] (c : List I → A) : List I → A
  | [] => 0
  | x :: s => c s - cob (fun t => c (x :: t)) s

def meet {I T : Type*} (U : I → Set T) (s : List I) : Set T := {z | ∀ i ∈ s, z ∈ U i}

variable {J : Type} [Fintype J] [DecidableEq J]

def herm (H : Matrix J J ℂ) (z w : J → ℂ) : ℂ := z ⬝ᵥ (H *ᵥ star w)

variable (J) in
abbrev Frac : Type := (J → ℂ) → (J → ℂ) → ℂ

def push (γ : GL J ℂ) : Frac J →ₗ[ℂ] Frac J where
  toFun α l u := γ.val.det * α (γ⁻¹.val *ᵥ l) (u ᵥ* γ.val)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

def gaussAt (H : J → Matrix J J ℂ) (α : Frac J) (t : J → ℝ) : ℂ :=
  ∑' l : J → ℂ, α l ((∑ i, (t i : ℂ) • H i) *ᵥ star l) * Complex.exp (-herm (∑ i, (t i : ℂ) • H i) l l) *
    (Matrix.of fun i => H i *ᵥ star l).det

def gauss (H : J → Matrix J J ℂ) (α : Frac J) : ℂ := ∫ t in {t : J → ℝ | ∀ i, 0 < t i}, gaussAt H α t

variable {Γ I : Type} [Group Γ] [MulAction Γ I]

structure IsMetric (ρ : Γ →* GL J ℂ) (H : I → Matrix J J ℂ) : Prop where
  pos : ∀ i, (H i).PosDef
  smul : ∀ γ i z w, herm (H (γ • i)) ((ρ γ).val *ᵥ z) ((ρ γ).val *ᵥ w) = herm (H i) z w

structure IsCochain {F : Type} [Field F] {ι : ℂ →+* F} (ρ : Γ →* GL J ℂ) (β : List I → Frac J →ₛₗ[ι] F) : Prop where
  nil : β [] = 0
  smul : ∀ (γ : Γ) s α, β (s.map (γ • ·)) (push (ρ γ) α) = β s α

end ArtinSoluble.Z.K
