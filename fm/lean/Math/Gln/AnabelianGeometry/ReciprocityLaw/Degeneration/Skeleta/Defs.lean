import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.HomologyCovers.SubgroupCusps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
open Filter Topology

abbrev LocalGalois (q : ℕ) [Fact q.Prime] := PadicAlgCl q ≃ₐ[ℚ_[q]] PadicAlgCl q

variable {q : ℕ} [Fact q.Prime] {G B L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def IsResidualPower (σ : LocalGalois q) (Q : ℕ) : Prop := ∀ x, ‖x‖ ≤ 1 → ‖σ x - x ^ Q‖ < 1

structure IsCurveGroup (D : Subgroup G) (I : B → Subgroup G) (m : ℤ) : Prop where
  le : ∀ b, I b ≤ D
  procyclicClosure : ∀ b, ∃ y, I b = (Subgroup.zpowers y).topologicalClosure
  hurwitz : ∀ U, IsOpenIn U D → ∃ γ : ℕ,
    (2 * γ + (cusps U D I).ncard : ℤ) = 2 + U.relIndex D * m ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], Module.rank (ZMod ℓ) (homs (ZMod ℓ) U (conjugates D I)) ≤ (2 * γ : ℕ)
  residue : ∀ U, IsOpenIn U D → ∀ (n : ℕ) [NeZero n], ∀ f ∈ homs (ZMod n) U ∅, ∀ b, ∀ d ∈ D,
    (∀ b', ∀ d' ∈ D, ¬ (b' = b ∧ d' ∈ DoubleCoset.doubleCoset d U (I b)) →
      ∀ y ∈ conjugate d' (I b'), f y = 0) → ∀ y ∈ conjugate d (I b), f y = 0

structure IsComponent (π : G →* LocalGalois q) (N : Subgroup G) (M : B → Subgroup G) (m : ℤ) :
    Prop where
  isClosed : IsClosed (N : Set G)
  isClosed_flag : ∀ b, IsClosed (M b : Set G)
  curve : IsCurveGroup (N ⊓ π.ker) (fun b => M b ⊓ π.ker) m
  lifts : ∀ᶠ σ in 𝓝 1, ∃ e ∈ N, π e = σ
  lifts_flag : ∀ b, ∀ᶠ σ in 𝓝 1, ∃ e ∈ N ⊓ M b, π e = σ
  inertia : ∀ᶠ σ in 𝓝 1, IsResidualPower σ 1 →
    ∃ e ∈ N, π e = σ ∧ ∀ d ∈ N ⊓ π.ker, Commute e d
  frobenius : ∀ U, IsOpenIn U (N ⊓ π.ker) → ∀ e ∈ N, ∀ Q, 1 < Q → IsResidualPower (π e) Q →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∀ f ∈ homs ℚ_[ℓ] U ∅, (∀ x, f (e * x * e⁻¹) = f x) → f = 0

structure Skeleton (π : G →* LocalGalois q) (P : Subgroup G) (C : L → Subgroup G) (m : ℤ) where
  V : Type
  E : Type
  [fintypeV : Fintype V]
  [fintypeE : Fintype E]
  [nonempty : Nonempty V]
  vertex : E × Bool ⊕ L → V
  N : V → Subgroup G
  M : E → Subgroup G
  t : E × Bool ⊕ L → P
  weight : V → ℤ
  sum_weight : ∑ v, weight v = m
  isClosed : IsClosed (P : Set G)
  le_ker : P ≤ π.ker
  vertex_le : ∀ v, N v ⊓ π.ker ≤ P
  component : ∀ v, IsComponent π (N v)
    (fun b : {b // vertex b = v} => conjugate (t b : G) (Sum.elim (fun h => M h.1) C b.1)) (weight v)
  connected : ∀ φ : V → P → Prop, (∀ v, IsLocallyConstant (φ v)) →
    (∀ v (x d : P), (d : G) ∈ N v → (φ v (x * d) ↔ φ v x)) →
    (∀ e x, φ (vertex (.inl (e, false))) (x * (t (.inl (e, false)))⁻¹) ↔
      φ (vertex (.inl (e, true))) (x * (t (.inl (e, true)))⁻¹)) → ∀ v w x y, φ v x → φ w y

namespace Skeleton
attribute [instance] fintypeV fintypeE nonempty
variable {π : G →* LocalGalois q} {P : Subgroup G} {C : L → Subgroup G} {m : ℤ}
  (S : Skeleton π P C m)

abbrev vertexGroup (v : S.V) : Subgroup G := S.N v ⊓ π.ker

abbrev edgeGroup (e : S.E) : Subgroup G := S.M e ⊓ π.ker

abbrev flagGroup (v : S.V) (b : {b // S.vertex b = v}) : Subgroup G :=
  conjugate (S.t b : G) (Sum.elim (fun h => S.M h.1) C b.1) ⊓ π.ker

def IsStable : Prop := ∀ v, 0 < S.weight v

end Skeleton

def HasSurfaceRanks (q : ℕ) (P : Subgroup G) (I : L → Subgroup G) (m : ℤ) : Prop :=
  ∀ U, IsOpenIn U P → ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ q → 2 + U.relIndex P * m ≤
    (Module.finrank ℚ_[ℓ] (homs ℚ_[ℓ] U (conjugates P I)) + (cusps U P I).ncard : ℤ)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
