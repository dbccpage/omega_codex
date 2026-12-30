import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.Defs
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Defs
noncomputable section
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
open PerfectRings Matrix Function
open scoped Classical
open ArtinSoluble.Z.K (cob)
variable {p : ℕ} [hp : Fact p.Prime] {E 𝔞 𝔟 k J : Type} [Field E] [CharZero E] [Field k] [CharP k p] [TopologicalSpace k] [DiscreteTopology k]
  [AddCommGroup 𝔞] [Module E 𝔞] [TopologicalSpace 𝔞] [Tate 𝔞] [ContinuousConstSMul E 𝔞] [One 𝔞]
  [AddCommGroup 𝔟] [Module E 𝔟] [TopologicalSpace 𝔟] [Tate 𝔟] [ContinuousConstSMul E 𝔟] [One 𝔟] [Fintype J] [DecidableEq J]

def dual : GL J E →* GL J E :=
  .mk' (fun γ => ⟨γ⁻¹.valᵀ, γ.valᵀ, by rw [← transpose_mul, γ.mul_inv, transpose_one], by rw [← transpose_mul, γ.inv_mul, transpose_one]⟩)
    fun _ _ => Units.ext (transpose_mul _ _)

@[ext] structure TwistedAffineMap (r : GL J E →* GL J E) where
  v : J → E
  γ : GL J E

namespace TwistedAffineMap
variable {r : GL J E →* GL J E}
instance instMul : Mul (TwistedAffineMap r) := ⟨fun a b => ⟨a.v + (r a.γ).val *ᵥ b.v, a.γ * b.γ⟩⟩
instance instOne : One (TwistedAffineMap r) := ⟨0, 1⟩
instance instInv : Inv (TwistedAffineMap r) := ⟨fun a => ⟨-((r a.γ⁻¹).val *ᵥ a.v), a.γ⁻¹⟩⟩
@[simp] theorem mul_v (a b : TwistedAffineMap r) : (a * b).v = a.v + (r a.γ).val *ᵥ b.v := rfl
@[simp] theorem mul_γ (a b : TwistedAffineMap r) : (a * b).γ = a.γ * b.γ := rfl
@[simp] theorem one_v : (1 : TwistedAffineMap r).v = 0 := rfl
@[simp] theorem one_γ : (1 : TwistedAffineMap r).γ = 1 := rfl
@[simp] theorem inv_v (a : TwistedAffineMap r) : a⁻¹.v = -((r a.γ⁻¹).val *ᵥ a.v) := rfl
@[simp] theorem inv_γ (a : TwistedAffineMap r) : a⁻¹.γ = a.γ⁻¹ := rfl
instance instGroup : Group (TwistedAffineMap r) := .ofLeftAxioms (fun _ _ _ => by ext1 <;> simp [mulVec_add, add_assoc, mul_assoc]) (fun _ => by ext1 <;> simp) fun _ => by ext1 <;> simp
@[simps] def lin : TwistedAffineMap r →* GL J E := ⟨⟨γ, rfl⟩, fun _ _ => rfl⟩
end TwistedAffineMap

structure IsTr (ω : GL J E →* k) (n : ℕ) (tr : List (TwistedAffineMap (.id (GL J E))) → ((J → 𝔟) → k) →ₗ[k] k) : Prop where
  deg : ∀ s, s.length ≠ n + 1 → ∀ φ, IsSch φ → tr s φ = 0
  eqv : ∀ a s φ, IsSch φ → tr (List.map (a * ·) s) φ = ω a.γ * tr s fun l => φ (line 𝔟 a.v 1 + mat 𝔟 a.γ.val l)
  closed : ∀ s φ, IsSch φ → cob (tr · φ) s = 0
  ne : ∃ (t : Fin n → J → E) (U : Set (J → 𝔟)), Kron.IsTest .univ U ∧ (∀ i l, l + line 𝔟 (t i) 1 ∈ U ↔ l ∈ U) ∧
    Kron.kuhn (tr · (U.indicator 1)) (fun T => ⟨∑ i ∈ T, t i, 1⟩) ≠ 0

variable (E J) in
abbrev Vec : Type := {v : J → E // v ≠ 0}

variable (E J) in
abbrev JoinLabel : Type := Option (Option (Vec E J))

def vecs {G : Type} (s : List (G × JoinLabel E J)) : Set (J → E) := Subtype.val '' {v | ∃ x ∈ s, x.2 = some (some v)}

variable (𝔟 k) in
def off (S : Set (J → E)) : Set (J → 𝔟) := {l | ∃ ξ : AddChar (J → 𝔟) k, Continuous ξ ∧ (∀ v ∈ S, ∀ y, ξ (line 𝔟 v y) = 1) ∧ ξ l ≠ 1}

def topList {G : Type} [One G] {n : ℕ} (e : Fin n ≃ J) (w : JoinLabel E J) : List (G × JoinLabel E J) := (1, w) :: .ofFn fun i => (1, some (some ⟨_, std_ne E (e i)⟩))

structure IsJoin {n : ℕ} (D : Kernel p E 𝔞 𝔟 k) (ω : GL J E →* k) (e : Fin n ≃ J)
    (Z : List (GL J E × JoinLabel E J) → ((J → 𝔞) × (J → 𝔟) → k) → PseudoMeasureFunctions 𝔞 𝔟 k J) : Prop where
  deg : ∀ s φ, s.length ≠ n + 1 → Z s φ = 0
  add : ∀ s φ ψ, IsSch φ → IsSch ψ → Z s (φ + ψ) = Z s φ + Z s ψ
  closed : ∀ s φ, IsSch φ → cob (Z · φ) s = 0
  eqv : ∀ γ s φ, IsSch φ → Z (List.map (Prod.map (γ * ·) (Option.map (Option.map fun v : Vec E J =>
      ⟨γ.val *ᵥ v.1, fun h => v.2 (mulVec_injective_of_isUnit γ.isUnit (h.trans (mulVec_zero _).symm))⟩))) s)
    (fun y => φ (mat 𝔞 γ.valᵀ y.1, mat 𝔟 γ⁻¹.val y.2)) = ω γ • glAmbientAction γ (Z s φ)
  mem : ∀ s φ, IsSch φ → Z s φ ∈ (D.arr J).ArrangementSubalgebra (vecs s)
  zero : ∀ s φ, IsSch φ → (∀ x ∈ s, x.2 ≠ none) → (∀ x ∈ s, x.2 ≠ some none) → Z s φ = 0
  loc : ∀ s φ, IsSch φ → (∀ x ∈ s, x.2 ≠ none) → ∀ x, (∀ l, φ (x, l) = 0) → Z s φ x = 0
  res : ∃ ρ, IsRes E ρ ∧ ∀ φ, IsSch φ → ∀ x, Z (topList e (some none)) φ x = ρ fun l => φ (x, l)
  memR : ∀ s φ, IsSch φ → (∀ x ∈ s, x.2 ≠ some none) → Z s φ ∈ (D.arr J).R (vecs s)
  supp : ∀ s φ, IsSch φ → (∀ x ∈ s, x.2 ≠ some none) → (∀ y, φ y ≠ 0 → y.2 ∈ off 𝔟 k (vecs s)) → Z s φ = 0
  twist : ∀ ξ c φ, IsSch φ → (∀ i y, φ y ≠ 0 → y.2 ∈ off 𝔟 k (std E '' {i}ᶜ)) →
    Z (topList e none) (fun y => (ξ : AddChar (J → 𝔟) k) y.2 * φ y) = conj (PseudoMeasure.twist ξ c) id (Z (topList e none) φ)

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
