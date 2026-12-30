import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.FrattiniQuotient

namespace PadicSections
namespace G
namespace QuotientMapKernel

open FrattiniQuotient

theorem ker_quotientGroup_map_eq_ker_map_mk {G₁ G₀ : Type} [Group G₁] [Group G₀] (f : G₁ →* G₀)
    (N₁ : Subgroup G₁) [N₁.Normal] (N₀ : Subgroup G₀) [N₀.Normal]
    (hN : N₁.map f = N₀) (hle : N₁ ≤ N₀.comap f) :
    (QuotientGroup.map N₁ N₀ f hle).ker = f.ker.map (QuotientGroup.mk' N₁) := by
  have e1 : f.ker.map (QuotientGroup.mk' N₁) = (N₁ ⊔ f.ker).map (QuotientGroup.mk' N₁) := by
    rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq]
  rw [e1]
  ext y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N₁ y
  rw [mem_map_mk _ _ le_sup_left, MonoidHom.mem_ker, ← Subgroup.comap_map_eq, Subgroup.mem_comap, hN]
  change QuotientGroup.mk' N₀ (f g) = 1 ↔ _
  exact QuotientGroup.eq_one_iff _

theorem map_mk_ker {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] (hN : IsOpen (N : Set G)) (U : Set G) :
    ((Subgroup.normalClosure U).topologicalClosure).map (QuotientGroup.mk' N) =
      Subgroup.normalClosure (QuotientGroup.mk' N '' U) := by
  rw [map_closure_mk N hN, Subgroup.map_normalClosure _ _ (QuotientGroup.mk'_surjective N)]

theorem quotientGroup_map_mk {G₁ G₀ : Type} [Group G₁] [Group G₀] (f : G₁ →* G₀) (N₁ : Subgroup G₁) [N₁.Normal]
    (N₀ : Subgroup G₀) [N₀.Normal] (hle : N₁ ≤ N₀.comap f) (g : G₁) :
    QuotientGroup.map N₁ N₀ f hle (QuotientGroup.mk' N₁ g) = QuotientGroup.mk' N₀ (f g) := rfl

end QuotientMapKernel
end G
end PadicSections
