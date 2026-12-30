import Gln.ArtinConjecture.AllFields.RigidSpaces.Defs
namespace ArtinAllFields.CyclicPatchedModules
open IsLocalRing Ideal
variable {A ι : Type} [CommRing A]

def Reg (𝔞 : Ideal A) (x : A) : Prop := ∀ y, x * y ∈ 𝔞 → y ∈ 𝔞
def Ann (𝔞 : Ideal A) (x y : A) : Prop := ∀ z, x * z ∈ 𝔞 ↔ z ∈ 𝔞 ⊔ span {y}

variable (p q : ℕ) (u : ι → A) (σ : ι) (𝔯 𝔞 : Ideal A) (L L' : A) (dL : ι → A)

structure IsRoot [IsLocalRing A] (s : A) : Prop where
  prime : p.Prime
  odd : p ≠ 2
  pow : ∃ e, q = p ^ (e + 1)
  p_mem : (p : A) ∈ maximalIdeal A
  order : (1 + s) ^ q = 1

def FlatOver {G : Type} [CommGroup G] (χ : G →* A) : Prop :=
  ((Ideal.Quotient.mk 𝔞).comp (MonoidAlgebra.lift ℤ A G χ).toRingHom).Flat

structure IsUnits [IsLocalRing A] : Prop extends IsRoot p q (u σ) where
  u_mem : ∀ a, u a ∈ maximalIdeal A
  reg_p : Reg ⊥ (p : A)
  reg : ∀ (J : Set ι) (a), a ≠ σ → a ∉ J → Reg (span {(p : A)} ⊔ span (u '' J)) (u a)
  free : ∀ J : Set ι, σ ∉ J → Ann (span {(p : A)} ⊔ span (u '' J)) (u σ) (u σ ^ (q - 1))

structure IsSimple : Prop where
  cm : IsCM (A ⧸ 𝔯)
  reg_p : Reg 𝔯 (p : A)
  reg_L : Reg (𝔯 ⊔ span {(p : A)}) L
  unit : ∃ a ≠ σ, IsUnit (dL a)
  ne : L' ∉ 𝔯 ⊔ span {(p : A), L}
  dσ : 𝔯 ⊔ span {(p : A), L, L'} = 𝔯 ⊔ span {(p : A), L, dL σ}

structure IsFirst : Prop where
  u_mem : ∀ a, u a ∈ 𝔯
  quot : ∀ a, IsUnit (dL a) → 𝔞 ⊔ span {u a} = 𝔯 ⊔ span {L}
  law : ∀ a b γ, u b - u a * γ ∈ 𝔞 ⊔ span {(p : A)} → dL b - dL a * γ ∈ 𝔯 ⊔ span {(p : A), L}

def IsThin : Prop := (𝔯 ⊔ span {(p : A), L}).minimalPrimes ⊆ (𝔞 ⊔ span {(p : A)}).minimalPrimes

structure IsStep : Prop extends IsFirst p u 𝔯 𝔞 L dL where
  cm : IsCM (A ⧸ 𝔞)
  reg_p : Reg 𝔞 (p : A)
  free : Ann (𝔞 ⊔ span {(p : A)}) (u σ) (u σ ^ (q - 1))
  pair : ∀ a γ, IsUnit (dL a) → u σ - u a * γ ∈ 𝔞 → Ann (𝔞 ⊔ span {u σ}) (u a) γ ∧ Ann (𝔞 ⊔ span {u σ}) γ (u a)
  gamma : ∀ a γ, IsUnit (dL a) → u σ - u a * γ ∈ 𝔞 → 𝔯 ⊔ span {L, γ} = 𝔯 ⊔ span {L, L'}

end ArtinAllFields.CyclicPatchedModules
