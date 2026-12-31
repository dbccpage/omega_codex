import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace KummerSplittingField

open Polynomial

variable {F : Type} [Field F]

def kummerPolynomial {ι : Type} [Fintype ι] [DecidableEq F] (n : ℕ) (f : ι → F) : F[X] :=
  ∏ a ∈ Finset.univ.image f, (X ^ n - C a)

theorem kummerPolynomial_ne {ι : Type} [Fintype ι] [DecidableEq F] {n : ℕ} (hn : 0 < n) (f : ι → F) :
    kummerPolynomial n f ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun a _ => X_pow_sub_C_ne_zero hn a

theorem kummerPolynomial_sep {ι : Type} [Fintype ι] [DecidableEq F] {n : ℕ} (hn : (n : F) ≠ 0) (f : ι → F)
    (hf : ∀ i, f i ≠ 0) : (kummerPolynomial n f).Separable := by
  apply separable_prod'
  · intro a _ b _ hab
    refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
    have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have : C (b - a)⁻¹ * (X ^ n - C a) + -C (b - a)⁻¹ * (X ^ n - C b) = C ((b - a)⁻¹ * (b - a)) := by
      rw [C_mul, C_sub]; ring
    rw [this, inv_mul_cancel₀ hba, C_1]
  · intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact separable_X_pow_sub_C _ hn (hf i)

variable {Om : Type} [Field Om] [Algebra F Om]

theorem mem_kummerPolynomial_rootSet {ι : Type} [Fintype ι] [DecidableEq F] {n : ℕ} (hn : 0 < n) (f : ι → F)
    (y : Om) : y ∈ (kummerPolynomial n f).rootSet Om ↔ ∃ i, y ^ n = algebraMap F Om (f i) := by
  rw [mem_rootSet, kummerPolynomial, map_prod]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨a, ha, h0⟩ := Finset.prod_eq_zero_iff.1 h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    refine ⟨i, ?_⟩
    simpa [sub_eq_zero] using h0
  · rintro ⟨i, hi⟩
    refine ⟨(kummerPolynomial_ne hn f), Finset.prod_eq_zero (Finset.mem_image_of_mem f (Finset.mem_univ i)) ?_⟩
    simp [hi]

theorem adjoin_preimage_top (s : Set Om) :
    IntermediateField.adjoin F (((IntermediateField.adjoin F s).val) ⁻¹' s) = ⊤ := by
  set E := IntermediateField.adjoin F s
  apply eq_top_iff.2
  intro z _
  have hz : (z : Om) ∈ (IntermediateField.adjoin F ((E.val) ⁻¹' s)).map E.val := by
    rw [IntermediateField.adjoin_map]
    have : E.val '' ((E.val) ⁻¹' s) = s := by
      rw [Set.image_preimage_eq_inter_range]
      apply Set.inter_eq_left.2
      intro x hx
      exact ⟨⟨x, IntermediateField.subset_adjoin F s hx⟩, rfl⟩
    rw [this]; exact z.2
  obtain ⟨w, hw, hwz⟩ := (IntermediateField.mem_map _).1 hz
  have : w = z := Subtype.ext hwz
  rwa [← this]

end KummerSplittingField
end G
end PadicSections
