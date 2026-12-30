import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.LAdicLogarithm.Statement
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.InducedFunctions.Orthogonality

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open BigOperators Finset

theorem npoSpan_key {G E : Type} [Group G] [Fintype G] [DecidableEq G] [Field E] [IsAlgClosed E]
    [CharZero E] (g : G) :
    (fun y : G => ∑ x : G, if x * y * x⁻¹ = g then (1 : E) else 0) ∈
      Submodule.span E {φ : G → E | ∃ (C : Subgroup G) (_ : IsCyclic C)
        (_ : DecidablePred (· ∈ C)) (η : C →* Eˣ), φ = indFun C η} := by
  classical
  let C : Subgroup G := Subgroup.zpowers g
  letI inst : DecidablePred (· ∈ C) := Classical.decPred _
  obtain ⟨η, hη⟩ := PadicSections.G.CyclicCharacterOrthogonality.faithful E C
  let g0 : C := ⟨g, Subgroup.mem_zpowers g⟩
  have hN : (Nat.card C : E) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := C)).ne'
  have hx : ∀ y x : G, (∑ k ∈ range (Nat.card C), (((η g0)⁻¹ ^ k : Eˣ) : E) *
      (if h : x * y * x⁻¹ ∈ C then (((η ^ k) ⟨x * y * x⁻¹, h⟩ : Eˣ) : E) else 0)) =
      if x * y * x⁻¹ = g then (Nat.card C : E) else 0 := by
    intro y x
    by_cases h : x * y * x⁻¹ ∈ C
    · simp only [h, dite_true, MonoidHom.pow_apply]
      rw [PadicSections.G.CyclicCharacterOrthogonality.orth η hη g0 ⟨x * y * x⁻¹, h⟩]
      simp [g0, Subtype.ext_iff]
    · have hne : x * y * x⁻¹ ≠ g := fun e => h (e ▸ Subgroup.mem_zpowers g)
      simp [h, hne]
  have heq : (fun y : G => ∑ x : G, if x * y * x⁻¹ = g then (1 : E) else 0) =
      ∑ k ∈ range (Nat.card C), (((η g0)⁻¹ ^ k : Eˣ) : E) • indFun C (η ^ k) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, indFun, Nat.card_eq_fintype_card]
    simp only [Nat.card_eq_fintype_card] at hx
    calc (∑ x : G, if x * y * x⁻¹ = g then (1 : E) else 0)
        = (Fintype.card C : E)⁻¹ * ∑ x : G, (if x * y * x⁻¹ = g then (Fintype.card C : E) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs
          · rw [Nat.card_eq_fintype_card] at hN
            exact (inv_mul_cancel₀ hN).symm
          · simp
      _ = _ := by
          simp_rw [← hx y, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
  rw [heq]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨C, inferInstance, inst, η ^ k, rfl⟩

theorem span_holds : Span := by
  intro G E _ _ _ _ _ _ f hf
  classical
  have hG : (Fintype.card G : E) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hf' : f = ∑ g : G, ((Fintype.card G : E)⁻¹ * f g) •
      (fun y : G => ∑ x : G, if x * y * x⁻¹ = g then (1 : E) else 0) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have : ∀ x : G, f (x * y * x⁻¹) = f y := fun x => hf y x
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [hf']
  exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (npoSpan_key g)

end FunctionFieldLFunctionRoots
end G
end PadicSections
