import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
open Filter Topology Pointwise

def IsPlace (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (W : ValuationSubring Ω) : Prop :=
  W ≠ ⊤ ∧ ∀ c, algebraMap k Ω c ∈ W

def LineSkeleton : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (G Ω L : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [Field Ω] [Algebra (PadicAlgCl q) Ω] [MulSemiringAction G Ω]
    [Fintype L] (π : G →* LocalGalois q) (x : Ω) (W : L → ValuationSubring Ω),
    Continuous π → IsOpen (Set.range π) → IsPrimeTo q π.ker → (∀ z : Ω, IsOpen {g : G | g • z = z}) →
    (∀ (g : G) c, g • algebraMap _ Ω c = algebraMap _ Ω (π g c)) →
    (∀ g : G, (∀ z : Ω, g • z = z) → g = 1) → Transcendental (PadicAlgCl q) x → (∀ g : G, g • x = x) →
    (∀ z : Ω, (∀ g ∈ π.ker, g • z = z) → z ∈ IntermediateField.adjoin (PadicAlgCl q) {x}) →
    (∀ l, IsPlace (PadicAlgCl q) (W l)) → (∃ l, x ∉ W l) → (∃ l, x ∈ W l) →
    (∀ l l', ∀ g ∈ π.ker, g • W l = W l' → l = l') →
    (∀ V : ValuationSubring Ω, IsPlace (PadicAlgCl q) V → (∃ l, ∃ g ∈ π.ker, g • W l = V) ∨
      ∀ g ∈ π.ker, g • V = V → g = 1) →
    Nonempty (Skeleton π π.ker (fun l => MulAction.stabilizer G (W l)) (Fintype.card L - 2))

def SkeletonImage : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (G H L : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [TotallyDisconnectedSpace H] [Finite L] (f : G →* H) (π : H →* LocalGalois q) (P : Subgroup G)
    (C : L → Subgroup G) (m : ℤ), Continuous f → Continuous π → Skeleton (π.comp f) P C m →
    Nonempty (Skeleton π (P.map f) (fun l => (C l).map f) m)

def SkeletonCover : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (G H L L' : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [TotallyDisconnectedSpace H] [Finite L] (j : H →* G) (π : G →* LocalGalois q) (P : Subgroup G)
    (C : L → Subgroup G) (m : ℤ) (l : L' → L) (x : L' → P), IsOpenEmbedding j → Continuous π →
    (∀ l₀, ∀ y ∈ P, ∃! i, l i = l₀ ∧
      y ∈ DoubleCoset.doubleCoset (x i : G) (j.range ⊓ P : Subgroup G) (C l₀ ⊓ π.ker : Subgroup G)) →
    Skeleton π P C m → Nonempty (Skeleton (π.comp j) (P.comap j)
      (fun i => (conjugate (x i : G) (C (l i))).comap j) (j.range.relIndex P * m))

def SkeletonCusps : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (G L L' : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [Finite L] (π : G →* LocalGalois q) (P : Subgroup G)
    (C : L → Subgroup G) (C' : L' → Subgroup G) (m : ℤ) (l : L' ↪ L), Continuous π →
    (∀ l₀ ∉ Set.range l, C l₀ ⊓ π.ker = ⊥) → (∀ i, IsClosed (C' i : Set G)) →
    (∀ i, ∃ x ∈ P, ∀ᶠ σ in 𝓝 1, ∀ e, π e = σ → (e ∈ C' i ↔ e ∈ conjugate x (C (l i)))) →
    Skeleton π P C m → Nonempty (Skeleton π P C' (m - Nat.card L + Nat.card L'))

def SkeletonStable : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (G L : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [Finite L] (π : G →* LocalGalois q) (P : Subgroup G)
    (C : L → Subgroup G) (m : ℤ), Continuous π → 0 < m → Skeleton π P C m →
    ∃ S : Skeleton π P C m, S.IsStable

section
variable {q : ℕ} [Fact q.Prime] {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {π : G →* LocalGalois q} {P : Subgroup G} {C : L → Subgroup G} {m : ℤ} (S : Skeleton π P C m)

structure Skeleton.IsExact : Prop where
  trace : ∀ U, IsOpenIn U P → (U.subgroupOf P).Normal → ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ q → ∀ g ∈ P,
    ∀ T : Module.End ℚ_[ℓ] (homs ℚ_[ℓ] U (conjugates P S.vertexGroup)),
      (∀ f x, (T f).1 x = f.1 (g * x * g⁻¹)) → LinearMap.trace _ _ T =
        1 - ∑ v, (fixedCosets U P (S.vertexGroup v) g : ℚ_[ℓ]) +
          ∑ e, (fixedCosets U P (S.edgeGroup e) g : ℚ_[ℓ])
  edge : IsEmpty L → S.IsStable → q ≠ 2 → ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ q → ∀ e,
    ∃ y ∈ S.edgeGroup e, ∃ f ∈ homs ℤ_[ℓ] (squares P) ∅, f y = 1
  cycles : IsEmpty L → S.IsStable → q ≠ 2 → Nonempty S.E → ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ q →
    2 ≤ Module.finrank ℚ_[ℓ] (homs ℚ_[ℓ] (squares P) (conjugates P S.vertexGroup))

end

def SkeletonExact : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (G L : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [Finite L] (π : G →* LocalGalois q) (P : Subgroup G)
    (C : L → Subgroup G) (m : ℤ) (S : Skeleton π P C m), Continuous π →
    HasSurfaceRanks q P (fun l => C l ⊓ π.ker) m → S.IsExact

def SkeletonAction : Prop :=
  ∀ (q ℓ : ℕ) [Fact q.Prime] [Fact ℓ.Prime] (G L : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [Finite L] (π : G →* LocalGalois q) (C : L → Subgroup G) (m : ℤ)
    (S : Skeleton π π.ker C m) (U : Subgroup G) (e : G), Continuous π → IsOpenIn U π.ker → U.Normal →
    let W := homs ℚ_[ℓ] U (conjugates π.ker S.vertexGroup)
    (∃ n > 0, ∀ f ∈ W, f ∘ MulAut.conj (e ^ n) = f) ∧
    (IsResidualPower (π e) 1 → ∃ n > 0, ∀ f ∈ homs ℚ_[ℓ] U ∅, f ∘ MulAut.conj (e ^ n) - f ∈ W) ∧
    ∀ Q > 1, IsResidualPower (π e) Q → ∀ f ∈ homs ℚ_[ℓ] U ∅, f ∘ MulAut.conj e - f ∈ W → f ∈ W

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
