import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.LAdicLogarithm.Statement
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.FiniteSumBound

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime]

theorem indFun_one_eq_index {G : Type} [Group G] [Fintype G] [DecidableEq G] (C : Subgroup G)
    [DecidablePred (· ∈ C)] (η : C →* (PadicAlgCl l)ˣ) :
    indFun C η 1 = (C.index : PadicAlgCl l) := by
  unfold indFun
  have h1 : ∀ x : G, x * 1 * x⁻¹ ∈ C := fun x => by simp [C.one_mem]
  have h2 : ∀ x : G, ((η ⟨x * 1 * x⁻¹, h1 x⟩ : (PadicAlgCl l)ˣ) : PadicAlgCl l) = 1 := by
    intro x
    have : (⟨x * 1 * x⁻¹, h1 x⟩ : C) = 1 := by ext; simp
    rw [this, map_one, Units.val_one]
  have hs : (∑ x : G, if h : x * 1 * x⁻¹ ∈ C then ((η ⟨x * 1 * x⁻¹, h⟩ : (PadicAlgCl l)ˣ) :
      PadicAlgCl l) else 0) = ∑ _x : G, (1 : PadicAlgCl l) :=
    Finset.sum_congr rfl fun x _ => by rw [dif_pos (h1 x)]; exact h2 x
  rw [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hc := C.card_mul_index
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  have hC0 : (Fintype.card C : PadicAlgCl l) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← hc, Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ hC0, one_mul]

theorem norm_indFun_le_norm_inv_card {G : Type} [Group G] [Fintype G] [DecidableEq G] (C : Subgroup G)
    [DecidablePred (· ∈ C)] (η : C →* (PadicAlgCl l)ˣ) (g : G) :
    ‖indFun C η g‖ ≤ ‖((Fintype.card C : PadicAlgCl l))⁻¹‖ := by
  unfold indFun
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
  split_ifs with h
  · exact (norm_units_eq_one_of_pow_eq_one _ (Fintype.card C) Fintype.card_pos
      (by rw [← map_pow, pow_card_eq_one, map_one])).le
  · simp

theorem indFun_pow_eq_index_and_bounded {G : Type} [Group G] [Fintype G] [DecidableEq G] (C : Subgroup G)
    [DecidablePred (· ∈ C)] (η : C →* (PadicAlgCl l)ˣ) (hG : IsPGroup l G) :
    ∃ a : ℕ, ∃ B0 : ℝ, 1 ≤ B0 ∧
      (∀ g : G, ∀ j : ℕ, l ^ a ∣ j → indFun C η (g ^ j) = (C.index : PadicAlgCl l)) ∧
      ∀ g : G, ‖indFun C η g - C.index‖ ≤ B0 := by
  obtain ⟨a, ha⟩ := (IsPGroup.iff_card (p := l) (G := G)).1 hG
  refine ⟨a, max ‖((Fintype.card C : PadicAlgCl l))⁻¹‖ 1, le_max_right _ _, ?_, ?_⟩
  · intro g j hj
    obtain ⟨t, rfl⟩ := hj
    have : g ^ (l ^ a) = 1 := by
      rw [← ha]; exact pow_card_eq_one'
    rw [pow_mul, this, one_pow, indFun_one_eq_index]
  · intro g
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_indFun_le_norm_inv_card C η g) ?_)
    rw [norm_neg]; exact IsUltrametricDist.norm_natCast_le_one _ _

end FunctionFieldLFunctionRoots
end G
end PadicSections
