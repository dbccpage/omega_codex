import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Statement

namespace PadicSections
namespace G

def HasCharacterRankAtPower (l : ℕ) {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G) (c r : ℕ) : Prop :=
  Nat.card {f : H →* Multiplicative (ZMod (l ^ c)) // IsOpen ((f.ker : Subgroup H) : Set H)} =
    l ^ (c * r)

def OpenSubgroupRankFormula (l : ℕ) (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ κ m : ℕ, 0 < m ∧ ∀ H : Subgroup G, IsOpen (H : Set G) → ∀ c : ℕ, 1 ≤ c →
    HasCharacterRankAtPower l H c (κ + H.index * m)

def TransferRankLe (l : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G], l.Prime → CgProL l G →
    ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∀ g : G, g ∉ N →
      (∀ n ∈ N, g * n = n * g) → ∀ rN rH : ℕ, (∀ c : ℕ, 1 ≤ c → HasCharacterRankAtPower l N c rN) →
      (∀ c : ℕ, 1 ≤ c → HasCharacterRankAtPower l (N ⊔ Subgroup.zpowers g) c rH) → rN ≤ rH

def OpenSubgroupFiniteIndex : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (H : Subgroup G), IsOpen (H : Set G) → H.index ≠ 0

theorem cgFaithful_of {l : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (hl : l.Prime) (hP : CgProL l G) {d : ℕ}
    (hd : CgD l (⊤ : Subgroup G) d) (hSt : StableOpenNormalSubgroup l) (hT : TransferRankLe l)
    (hI : OpenSubgroupFiniteIndex) (hR : OpenSubgroupRankFormula l G) : CgFaithful G := by
  obtain ⟨κ, m, hm, hrk⟩ := hR
  intro U hU
  obtain ⟨N, hNn, hNo, hNU, -, -⟩ := hSt G d hl hP hd (MulEquiv.refl G) continuous_id U hU
  refine ⟨N, hNn, hNo, hNU, fun g hg => ?_⟩
  by_contra hc
  push Not at hc
  set K := N ⊔ Subgroup.zpowers g with hK
  have hKo : IsOpen (K : Set G) := Subgroup.isOpen_mono le_sup_left hNo
  have hle := hT G hl hP N hNn hNo g hg hc _ _ (hrk N hNo) (hrk K hKo)
  have hNK : N ≤ K := le_sup_left
  have hrel : N.relIndex K * K.index = N.index := Subgroup.relIndex_mul_index hNK
  have hr1 : N.relIndex K ≠ 1 := by
    rw [Ne, Subgroup.relIndex_eq_one]
    intro h
    exact hg (h (Subgroup.mem_sup_right (Subgroup.mem_zpowers g)))
  have hK0 : K.index ≠ 0 := hI G K hKo
  have hN0 : N.index ≠ 0 := hI G N hNo
  have hr0 : N.relIndex K ≠ 0 := by
    intro h; rw [h, zero_mul] at hrel; exact hN0 hrel.symm
  have h2 : 2 ≤ N.relIndex K := by omega
  have : K.index * m < N.index * m := by
    apply Nat.mul_lt_mul_of_pos_right _ hm
    rw [← hrel]
    have : 0 < K.index := Nat.pos_of_ne_zero hK0
    nlinarith
  omega

def DenseGenerationOfCharacterCount (l : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (d : ℕ), l.Prime → CgProL l G → CgD l (⊤ : Subgroup G) d →
    ∃ x : Fin d → G, Dense ((Subgroup.closure (Set.range x) : Subgroup G) : Set G)

def AutPrimePowerOrderOnFiniteQuotients (l : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G], l.Prime → CgProL l G → ∀ σ : G ≃* G, Continuous σ →
    (∀ χ : CgChar l (⊤ : Subgroup G), ∀ g : G,
      χ.1 ⟨σ g, Subgroup.mem_top _⟩ = χ.1 ⟨g, Subgroup.mem_top _⟩) →
    ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → N ≤ N.comap σ.toMonoidHom →
      ∃ a : ℕ, ∀ g : G, (σ^[l ^ a] g)⁻¹ * g ∈ N

end G
end PadicSections
