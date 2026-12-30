import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

namespace PadicSections
namespace G

theorem proL_of_continuousMulEquiv {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (l : ℕ) (e : G ≃ₜ* H) (hH : CgProL l H) : CgProL l G := by
  intro N hN hNo
  let f : H →* G := e.symm.toMulEquiv.toMonoidHom
  have hf : Function.Surjective f := e.symm.surjective
  obtain ⟨a, ha⟩ := hH (N.comap f) (hN.comap f)
    (hNo.preimage e.symm.continuous)
  exact ⟨a, (Subgroup.index_comap_of_surjective N hf).symm.trans ha⟩

theorem exists_dense_closure_of_continuousMulEquiv {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (e : G ≃ₜ* H) (s : Finset H) (hs : (Subgroup.closure (↑s : Set H)).topologicalClosure = ⊤) :
    ∃ (d : ℕ) (x : Fin d → G), Dense ((Subgroup.closure (Set.range x) : Subgroup G) : Set G) := by
  classical
  refine ⟨s.card, fun i => e.symm (s.equivFin.symm i), ?_⟩
  have hr : Set.range (fun i => e.symm (s.equivFin.symm i)) = e.symm '' (↑s : Set H) := by
    ext g
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, (s.equivFin.symm i).2, rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨s.equivFin ⟨h, hh⟩, by simp⟩
  have hD : Dense ((Subgroup.closure (↑s : Set H) : Subgroup H) : Set H) := by
    rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, hs]
    rfl
  have hm : ((Subgroup.closure (Set.range (fun i => e.symm (s.equivFin.symm i))) : Subgroup G) : Set G) =
      e.symm '' ((Subgroup.closure (↑s : Set H) : Subgroup H) : Set H) := by
    rw [hr]
    have := MonoidHom.map_closure (e.symm.toMulEquiv.toMonoidHom) (↑s : Set H)
    have h2 := congrArg (fun K : Subgroup G => (K : Set G)) this
    simp only [Subgroup.coe_map] at h2
    exact h2.symm
  rw [hm]
  exact (e.symm.surjective.denseRange).dense_image e.symm.continuous hD

end G
end PadicSections
