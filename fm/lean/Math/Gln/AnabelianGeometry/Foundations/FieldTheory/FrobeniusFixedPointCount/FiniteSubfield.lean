import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.Defs

noncomputable section

namespace PadicSections
namespace G
namespace BaseFieldPreimage

open Polynomial

lemma exists_of_pow_card {E K : Type} [Field E] [Fintype E] [Field K] (f : E →+* K) (u : K)
    (hu : u ^ Fintype.card E = u) : ∃ a : E, f a = u := by
  classical
  have hq : 1 < Fintype.card E := Fintype.one_lt_card
  set P : K[X] := X ^ Fintype.card E - X with hP
  have hP0 : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hq
  have hdeg : P.natDegree = Fintype.card E := FiniteField.X_pow_card_sub_X_natDegree_eq K hq
  have hsub : Finset.univ.image f ⊆ P.roots.toFinset := by
    intro v hv
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hv
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, hP]
    simp [← map_pow, FiniteField.pow_card]
  have hcard : P.roots.toFinset.card ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ]
    calc P.roots.toFinset.card ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := card_roots' P
      _ = _ := hdeg
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hu' : u ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, hP]
    simp [hu]
  rw [← heq] at hu'
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hu'
  exact ⟨a, ha⟩

variable {F : Type} [Field F] [Fintype F]

lemma down_map (a : F) : PreimageInBaseField (algebraMap F (AlgebraicClosure F) a) = a := by
  unfold PreimageInBaseField
  have h : ∃ b : F, algebraMap F (AlgebraicClosure F) b = algebraMap F (AlgebraicClosure F) a :=
    ⟨a, rfl⟩
  rw [dif_pos h]
  exact (algebraMap F (AlgebraicClosure F)).injective h.choose_spec

lemma map_down (u : AlgebraicClosure F) (hu : u ^ Fintype.card F = u) :
    algebraMap F _ (PreimageInBaseField u) = u := by
  obtain ⟨a, rfl⟩ := exists_of_pow_card (algebraMap F (AlgebraicClosure F)) u hu
  rw [down_map]

end BaseFieldPreimage
end G
end PadicSections
