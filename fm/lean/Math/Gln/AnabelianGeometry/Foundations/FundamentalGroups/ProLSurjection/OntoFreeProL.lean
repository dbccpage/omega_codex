import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.FreeGroupLifting
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.Hopfian

namespace PadicSections
namespace G
namespace HR

theorem bijective_of_surjective_onto_freeProL {l : ℕ} (hl : l.Prime)
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [TotallyDisconnectedSpace H] {d : ℕ} {b : Fin d → H} (hb : CgFreeOn l b)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (hG : CgProL l G) (y : Fin d → G)
    (hy : Dense ((Subgroup.closure (Set.range y) : Subgroup G) : Set G))
    (f : G →* H) (hf : Continuous f) (hs : Function.Surjective f) : Function.Bijective f := by
  classical
  have : T2Space G := t2Space_of_totallyDisconnected_group (E := G)
  obtain ⟨t, htc, hty⟩ := exists_continuous_hom_of_cgFreeOn hl hb hG y
  have htS : Function.Surjective t := by
    have hcl : IsClosed (Set.range t) :=
      (isCompact_range htc).isClosed
    have hle : ((Subgroup.closure (Set.range y) : Subgroup G) : Set G) ⊆ Set.range t := by
      have : Subgroup.closure (Set.range y) ≤ t.range := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨b i, hty i⟩
      intro g hg
      obtain ⟨h, rfl⟩ := this hg
      exact ⟨h, rfl⟩
    intro g
    have : g ∈ closure ((Subgroup.closure (Set.range y) : Subgroup G) : Set G) := hy g
    exact (closure_minimal hle hcl) this
  have hfg : ∃ s : Finset H, (Subgroup.closure (s : Set H)).topologicalClosure = ⊤ := by
    refine ⟨Finset.univ.image b, ?_⟩
    rw [eq_top_iff]
    intro h _
    have hr : ((Finset.univ.image b : Finset H) : Set H) = Set.range b := by
      ext z; simp
    rw [hr]
    show h ∈ closure _
    exact hb.1 h
  have hinj : Function.Injective (f.comp t) :=
    hopfian_injective_of_surjective hfg (f.comp t) (hf.comp htc) (hs.comp htS)
  refine ⟨?_, hs⟩
  intro g₁ g₂ h12
  obtain ⟨h₁, rfl⟩ := htS g₁
  obtain ⟨h₂, rfl⟩ := htS g₂
  have : h₁ = h₂ := hinj (by simpa using h12)
  rw [this]

end HR
end G
end PadicSections
