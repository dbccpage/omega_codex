import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.MayerVietoris.MayerVietorisBound

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
open Exact

variable {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Finite L]
  {q : ℕ} [Fact q.Prime] {π : G →* LocalGalois q} {P : Subgroup G} {C : L → Subgroup G} {m : ℤ}

theorem Exact.IsGaloisCover.of_normal {U : Subgroup G} (hP : IsClosed (P : Set G)) (hU : IsOpenIn U P)
    (hn : (U.subgroupOf P).Normal) : IsGaloisCover U P :=
  ⟨hU, fun x hx u hu => hn.conj_mem ⟨u, hU.le hu⟩ hu ⟨x, hx⟩,
    CurveGroupOperations.relIndex_ne_zero hP.isCompact hU.isOpen⟩

theorem Skeleton.lefschetz (S : Skeleton π P C m) (hπ : Continuous π)
    (hP : HasSurfaceRanks q P (fun l => C l ⊓ π.ker) m) (U : Subgroup G) (hU : IsOpenIn U P)
    (hn : (U.subgroupOf P).Normal) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ q) (g : G) (hg : g ∈ P)
    (T : Module.End ℚ_[ℓ] (homs ℚ_[ℓ] U (conjugates P S.vertexGroup)))
    (hT : ∀ f x, (T f).1 x = f.1 (g * x * g⁻¹)) : LinearMap.trace _ _ T =
      1 - ∑ v, (fixedCosets U P (S.vertexGroup v) g : ℚ_[ℓ]) +
        ∑ e, (fixedCosets U P (S.edgeGroup e) g : ℚ_[ℓ]) :=
  have := IsGaloisCover.of_normal S.isClosed hU hn
  trace_graphClasses S U _ (isSharp_padic U S hP ℓ hℓ hπ).graph ⟨g, hg⟩ T hT

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
