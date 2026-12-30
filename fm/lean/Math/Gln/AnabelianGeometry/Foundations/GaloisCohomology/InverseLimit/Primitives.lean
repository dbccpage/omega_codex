import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.Statement

namespace PadicSections
namespace G

open CategoryTheory

section
variable {D A : Type} [Group D] [TopologicalSpace D] [AddCommGroup A]
  [DistribMulAction D A] [TopologicalSpace A]

theorem continuous_limit_projection (L : FiniteModuleLimit D A) (a : L.I) : Continuous (L.p a) := by
  have : DiscreteTopology (L.X a) := ⟨rfl⟩
  have := L.top
  refine continuous_of_continuousAt_zero (L.p a) ?_
  rw [ContinuousAt, map_zero, nhds_discrete (L.X a), Filter.tendsto_pure]
  exact L.nhds0.mem_of_mem trivial

def primitivesInverseSystem (L : FiniteModuleLimit D A) (hG : L.Good) (f : D → A) : L.Iᵒᵖ ⥤ Type where
  obj a := {x : L.X a.unop // ∀ g : D, L.p a.unop (f g) = g • x - x}
  map {a b} h := TypeCat.ofHom (fun x => ⟨L.t b.unop a.unop h.unop.le x.1, fun g => by
    rw [← L.t_smul, ← map_sub, ← x.2 g, L.t_p]⟩)
  map_id a := by
    ext x; exact hG.1 _ _ x.1
  map_comp {a b c} h k := by
    ext x; exact (hG.2 _ _ _ _ _ x.1).symm

end

theorem inverseLimitCuspPrincipal_holds : InverseLimitCuspPrincipal := by
  intro ι D A _ _ _ _ _ _ c L hG hL f hf hcr hpr
  have hpf : ∀ a, Nonempty {x : L.X a // ∀ g : D, L.p a (f g) = g • x - x} := by
    intro a
    obtain ⟨b, hab, hb⟩ := hL a
    obtain ⟨m, hm⟩ := hb (fun g => L.p b (f g)) ((continuous_limit_projection L b).comp hf)
      (fun g h => by
        have := hcr g h
        simp only [MonoidHom.id_apply] at this ⊢
        rw [this, map_add, L.p_smul])
      (fun i => by
        obtain ⟨m, hm⟩ := hpr i
        refine ⟨L.p b m, ?_⟩
        simp only [MonoidHom.id_apply] at hm ⊢
        rw [hm, map_sub, L.p_smul])
    refine ⟨⟨m, fun g => ?_⟩⟩
    have := hm g
    simp only [MonoidHom.id_apply, L.t_p] at this
    exact this
  let F := primitivesInverseSystem L hG f
  have : ∀ j, Finite (F.obj j) := fun j => Subtype.finite
  have : ∀ j, Nonempty (F.obj j) := fun j => hpf j.unop
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system F
  obtain ⟨m, hm⟩ := L.lim (fun a => (s (Opposite.op a)).1) (fun a b h =>
    congrArg Subtype.val (hs (homOfLE h).op))
  refine ⟨m, fun g => ?_⟩
  rw [MonoidHom.id_apply, ← sub_eq_zero]
  apply L.sep
  intro a
  rw [map_sub, map_sub, L.p_smul, hm a, (s (Opposite.op a)).2 g, sub_self]

end G
end PadicSections
