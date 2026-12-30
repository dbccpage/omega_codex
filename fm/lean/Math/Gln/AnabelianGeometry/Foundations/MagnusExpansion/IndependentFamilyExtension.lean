import Gln.AnabelianGeometry.Foundations.MagnusExpansion.SymplecticFormReduction

namespace PadicSections
namespace MagnusFiltration

open Module

theorem exists_linearIndependent_extend_injective {K V ι N : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype ι] [Fintype N] (hN : Fintype.card N = finrank K V)
    (w : ι → V) (hw : LinearIndependent K w) (j : ι → N) (hj : Function.Injective j) :
    ∃ c : N → V, LinearIndependent K c ∧ ∀ i, c (j i) = w i := by
  classical
  let B := Module.Basis.sumExtend hw
  let T := Module.Basis.sumExtendIndex hw
  have : Finite (ι ⊕ T) := Module.Finite.finite_basis B
  have : Finite T := Finite.of_injective (Sum.inr : T → ι ⊕ T) Sum.inr_injective
  haveI : Fintype T := Fintype.ofFinite T
  have hB : Fintype.card (ι ⊕ T) = finrank K V := (Module.finrank_eq_card_basis B).symm
  have hC : Fintype.card {a : N // a ∉ Set.range j} = Fintype.card T := by
    rw [Fintype.card_subtype_compl, Set.card_range_of_injective hj]
    rw [Fintype.card_sum] at hB
    omega
  let e := Fintype.equivOfCardEq hC
  let φ : N → ι ⊕ T := fun a =>
    if h : a ∈ Set.range j then Sum.inl h.choose else Sum.inr (e ⟨a, h⟩)
  have hφ : Function.Injective φ := by
    intro a b hab
    simp only [φ] at hab
    split_ifs at hab with ha hb hb
    · have h1 := Sum.inl_injective hab
      rw [← ha.choose_spec, ← hb.choose_spec, h1]
    · exact congrArg Subtype.val (e.injective (Sum.inr_injective hab))
  refine ⟨B ∘ φ, B.linearIndependent.comp φ hφ, fun i => ?_⟩
  have hi : j i ∈ Set.range j := ⟨i, rfl⟩
  have h2 : hi.choose = i := hj hi.choose_spec
  simp only [Function.comp, φ, dif_pos hi, h2]
  simp only [B, Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.coe_extend]
  rfl

end MagnusFiltration
end PadicSections
