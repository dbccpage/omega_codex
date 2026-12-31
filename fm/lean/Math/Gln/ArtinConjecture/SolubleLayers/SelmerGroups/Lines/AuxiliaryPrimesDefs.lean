import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Defs
namespace ArtinSoluble.Aux

variable {p : ℕ} [Fact p.Prime]

def Generates (N : Subgroup (𝔾 p)) (𝒜 : Set (𝔾 p)) : Prop :=
  N ≤ (Subgroup.closure (𝒜 ∩ N)).topologicalClosure

abbrev Rich (K : Subgroup (𝔾 p)) (𝒜 : Set (𝔾 p)) : Prop := Generates (K ⊓ epsKer p) 𝒜

variable (p) in
noncomputable def epsMod (n : ℕ) : 𝔾 p →* ZMod (p ^ n) :=
  (PadicInt.toZModPow n).toMonoidHom.comp ((Units.coeHom _).comp (eps p).toMonoidHom)

structure IsAux (K : Subgroup (𝔾 p)) (T : Set (Place p)) (𝒜 : Set (𝔾 p)) (Q : Set (Place p)) :
    Prop where
  primeSet : IsPrimeSet K Q
  avoid : ∀ w ∈ Q, ∀ g : 𝔾 p, g • w ∉ T
  frob : ∀ w ∈ Q, ∃ q : Marked p, q.w ∈ Q ∧ w ∈ q.w.prime K ∧ q.IsOver K ∧ q.w.D ≤ K ∧
    (∃ a ∈ 𝒜, a ∈ K ∧ a⁻¹ * q.φ ∈ ramKer K T) ∧ (IsOpen 𝒜 → q.φ ∈ 𝒜)

def Onto (K : Subgroup (𝔾 p)) (A : Type) [AddCommGroup A] [TopologicalSpace A]
    (T Q : Set (Place p)) : Prop :=
  ∀ ⦃ι : Type⦄ (v : ι → Place p), (∀ i, v i ∈ T) → (∀ i j, ∀ g ∈ K, g • v i = v j → i = j) →
    ∀ f : ∀ i, ↥((v i).D ⊓ K) →ₜ* Multiplicative A, ∃ F : K →ₜ* Multiplicative A,
      (∀ i (x : K) (hx : ↑x ∈ (v i).D), F x = f i ⟨x, hx, x.2⟩) ∧
      (∀ w ∈ T, (∀ i, w ∉ (v i).prime K) → ∀ x : K, ↑x ∈ w.D → F x = 1) ∧
      ∀ w ∉ T ∪ Q, ∀ x : K, ↑x ∈ w.I → F x = 1

end ArtinSoluble.Aux
