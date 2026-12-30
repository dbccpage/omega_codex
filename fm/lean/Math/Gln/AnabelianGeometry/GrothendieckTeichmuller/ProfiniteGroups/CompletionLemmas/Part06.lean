import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Basic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part09

namespace PadicSections.GrothendieckTeichmullerTheory
namespace FreeProfiniteGroupLemmas

theorem FreeResiduallyFinite.extend {G : Type} [Group G] (T : Set G) [Finite T] (a : G) :
    ∃ σ : Equiv.Perm T, ∀ s t : T, a * s.1 = t.1 → σ s = t := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (f := fun s : {s : T // a * s.1 ∈ T} => s.1)
    (g := fun s : {s : T // a * s.1 ∈ T} => (⟨a * s.1.1, s.2⟩ : T))
    Subtype.val_injective
    (fun s t h => Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val h))))
  exact ⟨σ, fun s t h => (hσ ⟨s, h ▸ t.2⟩).trans (Subtype.ext h)⟩

theorem FreeResiduallyFinite.move {ι : Type} (T : Set (FreeGroup ι)) (σ : ι → Equiv.Perm T)
    (hσ : ∀ a (s t : T), FreeGroup.of a * s.1 = t.1 → σ a s = t) (h1 : 1 ∈ T) :
    ∀ L : List (ι × Bool), (∀ M, M <:+ L → FreeGroup.mk M ∈ T) →
      (FreeGroup.lift σ (FreeGroup.mk L) ⟨1, h1⟩).1 = FreeGroup.mk L := by
  intro L
  induction L with
  | nil => intro _; rw [← FreeGroup.one_eq_mk, map_one]; rfl
  | cons x L ih =>
    intro h
    have ih' := ih fun M hM => h M (hM.trans (List.suffix_cons x L))
    have hx := h _ List.suffix_rfl
    obtain ⟨a, b⟩ := x
    cases b
    · have e : FreeGroup.mk ((a, false) :: L) = (FreeGroup.of a)⁻¹ * FreeGroup.mk L := rfl
      rw [e] at hx ⊢
      rw [map_mul, map_inv, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply,
        ← hσ a ⟨_, hx⟩ (FreeGroup.lift σ (FreeGroup.mk L) ⟨1, h1⟩)
          (by rw [ih']; exact mul_inv_cancel_left _ _)]
      simp
    · have e : FreeGroup.mk ((a, true) :: L) = FreeGroup.of a * FreeGroup.mk L := rfl
      rw [e] at hx ⊢
      rw [map_mul, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply,
        hσ a _ ⟨_, hx⟩ (by rw [ih'])]

theorem RF_holds : FreeGroupResiduallyFinite := by
  intro ι
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨L, rfl⟩ : ∃ L, FreeGroup.mk L = g := Quot.exists_rep g
  let T : Set (FreeGroup ι) := {u | u ∈ L.tails.map FreeGroup.mk}
  have : Finite T := (List.finite_toSet _).to_subtype
  have hT : ∀ M, M <:+ L → FreeGroup.mk M ∈ T := fun M hM =>
    List.mem_map.2 ⟨M, (List.mem_tails _ _).2 hM, rfl⟩
  choose σ hσ using fun a : ι => FreeResiduallyFinite.extend T (FreeGroup.of a)
  have h := FreeResiduallyFinite.move T σ hσ (hT [] List.nil_suffix) L hT
  let _ : TopologicalSpace (Equiv.Perm T) := ⊥
  have : DiscreteTopology (Equiv.Perm T) := ⟨rfl⟩
  have : IsTopologicalGroup (Equiv.Perm T) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  rw [← Hat.lift_of (FreeGroup.lift σ), hg, map_one] at h
  exact h.symm

end FreeProfiniteGroupLemmas
end PadicSections.GrothendieckTeichmullerTheory
