import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.Statement

namespace PadicSections
namespace G

open CategoryTheory

theorem exists_section_finite_inverse_system {I : Type} [Preorder I] [IsDirected I (· ≤ ·)] {Y : I → Type}
    (r : ∀ a b, a ≤ b → Y b → Y a)
    (hid : ∀ a (h : a ≤ a) y, r a a h y = y)
    (hcomp : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c) y,
      r a b hab (r b c hbc y) = r a c (hab.trans hbc) y)
    (S : ∀ a, Set (Y a)) (hS : ∀ a b (h : a ≤ b) y, y ∈ S b → r a b h y ∈ S a)
    (hfin : ∀ a, (S a).Finite) (hne : ∀ a, (S a).Nonempty) :
    ∃ y : ∀ a, Y a, (∀ a, y a ∈ S a) ∧ ∀ a b (h : a ≤ b), r a b h (y b) = y a := by
  let F : Iᵒᵖ ⥤ Type :=
    { obj := fun j => S j.unop
      map := fun {j j'} f => TypeCat.ofHom (fun x => ⟨r j'.unop j.unop (leOfHom f.unop) x.1, hS _ _ _ _ x.2⟩)
      map_id := by
        intro j; ext x; exact hid _ _ _
      map_comp := by
        intro j j' j'' f g; ext x; exact (hcomp _ _ _ _ _ _).symm }
  have : ∀ j : Iᵒᵖ, Finite (F.obj j) := fun j => (hfin j.unop).to_subtype
  have : ∀ j : Iᵒᵖ, Nonempty (F.obj j) := fun j => (hne j.unop).to_subtype
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun a => (s (Opposite.op a)).1, fun a => (s (Opposite.op a)).2, ?_⟩
  intro a b h
  have := hs (homOfLE h).op
  exact congrArg Subtype.val this

theorem finiteModuleLimit_proj_surjective {D : Type} [Group D] [TopologicalSpace D] {A : Type} [AddCommGroup A]
    [DistribMulAction D A] [TopologicalSpace A] (L : FiniteModuleLimit D A) (hG : L.Good) (a : L.I) :
    Function.Surjective (L.p a) := by
  intro x
  obtain ⟨y, hyS, hyc⟩ := exists_section_finite_inverse_system (fun c b h z => L.t c b h z) hG.1 hG.2
    (fun c => {y : L.X c | ∃ d, ∃ hc : c ≤ d, ∃ ha : a ≤ d, ∃ z,
      L.t c d hc z = y ∧ L.t a d ha z = x})
    (by
      rintro c b h y ⟨d, hd, ha, z, rfl, hz⟩
      exact ⟨d, h.trans hd, ha, z, (hG.2 _ _ _ _ _ _).symm, hz⟩)
    (fun c => Set.toFinite _)
    (by
      intro c
      obtain ⟨d, hcd, had⟩ := exists_ge_ge c a
      obtain ⟨z, hz⟩ := L.t_surj a d had x
      exact ⟨_, d, hcd, had, z, rfl, hz⟩)
  obtain ⟨m, hm⟩ := L.lim y hyc
  refine ⟨m, ?_⟩
  rw [hm a]
  obtain ⟨d, hd, ha, z, h1, h2⟩ := hyS a
  rw [← h1]
  exact h2

end G
end PadicSections
