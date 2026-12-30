import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.Statement

namespace PadicSections
namespace G
namespace CrossedHomFiniteness

open CategoryTheory

theorem sec {I : Type} [Preorder I] [IsDirected I (· ≤ ·)] (Y : I → Type)
    (t : ∀ a b, a ≤ b → Y b → Y a) (hid : ∀ a (h : a ≤ a) y, t a a h y = y)
    (hcomp : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c) y, t a b hab (t b c hbc y) = t a c (hab.trans hbc) y)
    (S : ∀ a, Set (Y a)) (hfin : ∀ a, (S a).Finite) (hne : ∀ a, (S a).Nonempty)
    (hmap : ∀ a b (h : a ≤ b) y, y ∈ S b → t a b h y ∈ S a) :
    ∃ x : ∀ a, Y a, (∀ a, x a ∈ S a) ∧ ∀ a b (h : a ≤ b), t a b h (x b) = x a := by
  let F : Iᵒᵖ ⥤ Type :=
    { obj := fun j => S j.unop
      map := fun {j k} f => TypeCat.ofHom (fun y : S j.unop =>
        (⟨t k.unop j.unop (leOfHom f.unop) y.1, hmap _ _ _ _ y.2⟩ : S k.unop))
      map_id := by
        intro j; ext y; exact hid _ _ _
      map_comp := by
        intro j k l f g; ext y
        exact (hcomp _ _ _ _ _ _).symm }
  have : ∀ j : Iᵒᵖ, Finite (F.obj j) := fun j => (hfin j.unop).to_subtype
  have : ∀ j : Iᵒᵖ, Nonempty (F.obj j) := fun j => (hne j.unop).to_subtype
  obtain ⟨u, hu⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun a => (u (Opposite.op a)).1, fun a => (u (Opposite.op a)).2, fun a b h => ?_⟩
  have := hu (homOfLE h).op
  simpa [F] using congrArg Subtype.val this

section
variable {D P X : Type} [Group D] [Group P] [AddCommGroup X] [DistribMulAction D X]

theorem cross_one (π : P →* D) {f : P → X} (hf : IsCrossedHomThrough π f) : f 1 = 0 := by
  have h := hf 1 1
  simp only [mul_one, map_one, one_smul] at h
  have : f 1 + 0 = f 1 + f 1 := by rw [add_zero]; exact h
  exact (add_left_cancel this).symm

theorem cross_inv (π : P →* D) {f : P → X} (hf : IsCrossedHomThrough π f) (g : P) :
    f g⁻¹ = -((π g)⁻¹ • f g) := by
  have h := hf g⁻¹ g
  rw [inv_mul_cancel, cross_one π hf, map_inv] at h
  rw [eq_neg_iff_add_eq_zero]; exact h.symm

variable [TopologicalSpace P] [TopologicalSpace X] [DiscreteTopology X]

theorem ext_gen (π : P →* D) {s : Set P} (hs : closure (Subgroup.closure s : Set P) = Set.univ)
    {f₁ f₂ : P → X} (c₁ : Continuous f₁) (c₂ : Continuous f₂) (h₁ : IsCrossedHomThrough π f₁)
    (h₂ : IsCrossedHomThrough π f₂) (he : ∀ x ∈ s, f₁ x = f₂ x) : f₁ = f₂ := by
  have hE : IsClosed {g | f₁ g = f₂ g} := isClosed_eq c₁ c₂
  have hsub : (Subgroup.closure s : Set P) ⊆ {g | f₁ g = f₂ g} := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact he x hx
    | one => show f₁ 1 = f₂ 1; rw [cross_one π h₁, cross_one π h₂]
    | mul x y _ _ ihx ihy =>
      show f₁ (x * y) = f₂ (x * y)
      rw [h₁, h₂]; simp only [Set.mem_ofPred_eq] at ihx ihy; rw [ihx, ihy]
    | inv x _ ih =>
      show f₁ x⁻¹ = f₂ x⁻¹
      rw [cross_inv π h₁, cross_inv π h₂]; simp only [Set.mem_ofPred_eq] at ih; rw [ih]
  funext g
  have : g ∈ closure (Subgroup.closure s : Set P) := by rw [hs]; trivial
  exact (closure_minimal hsub hE) this

theorem fin_cross [Finite X] (π : P →* D) (hP : IsTopologicallyFG₂ P) :
    {f : P → X | Continuous f ∧ IsCrossedHomThrough π f}.Finite := by
  obtain ⟨s, hs, hcl⟩ := hP
  have := hs.to_subtype
  apply Set.Finite.of_finite_image (f := fun f : P → X => fun x : s => f x.1) (Set.toFinite _)
  rintro f₁ ⟨c₁, h₁⟩ f₂ ⟨c₂, h₂⟩ heq
  exact ext_gen π hcl c₁ c₂ h₁ h₂ (fun x hx => congrFun heq ⟨x, hx⟩)

end

end CrossedHomFiniteness
end G
end PadicSections
