import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.LinearCombinations

noncomputable section

open Classical

namespace PadicSections.G.FractionField₂

open PadicSections.G.ConstantFieldDescentStatement PadicSections.G.LinearCombinations

variable {K k Fk : Type} [Field K] [Field k] [Algebra K k] [Field Fk] [Algebra k Fk]
variable {L : IntermediateField K k} {W : ℕ → Fk}

theorem A_one (h0 : W 0 = 1) : (1 : Fk) ∈ A L W := h0 ▸ A_W 0

theorem A_const (h0 : W 0 = 1) {c : k} (hc : c ∈ L) : algebraMap k Fk c ∈ A L W := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact A_smul hc (A_one h0)

theorem A_neg {f : Fk} (hf : f ∈ A L W) : -f ∈ A L W := by
  rw [neg_eq_neg_one_mul, ← map_one (algebraMap k Fk), ← map_neg, ← Algebra.smul_def]
  exact A_smul (neg_mem (one_mem _)) hf

def Q (h0 : W 0 = 1) (hm : ∀ i j, W i * W j ∈ A L W) : Subfield Fk where
  carrier := {x | ∃ a ∈ A L W, ∃ b ∈ A L W, b ≠ 0 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨a', ha', b', hb', hb0', rfl⟩
    exact ⟨a * a', A_mul hm ha ha', b * b', A_mul hm hb hb', mul_ne_zero hb0 hb0',
      by rw [div_mul_div_comm]⟩
  one_mem' := ⟨1, A_one h0, 1, A_one h0, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨a', ha', b', hb', hb0', rfl⟩
    exact ⟨a * b' + b * a', A_add (A_mul hm ha hb') (A_mul hm hb ha'), b * b', A_mul hm hb hb',
      mul_ne_zero hb0 hb0', by rw [div_add_div _ _ hb0 hb0']⟩
  zero_mem' := ⟨0, A_zero, 1, A_one h0, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    exact ⟨-a, A_neg ha, b, hb, hb0, by rw [neg_div]⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    by_cases ha0 : a = 0
    · exact ⟨0, A_zero, 1, A_one h0, one_ne_zero, by simp [ha0]⟩
    · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩

theorem fK_le_Q_of_le (h0 : W 0 = 1) (hm : ∀ i j, W i * W j ∈ A L W) (F₀ : Subfield Fk)
    (hF : F₀ ≤ Q h0 hm) : fK L F₀ ≤ Q h0 hm := by
  refine Subfield.closure_le.2 (Set.union_subset ?_ hF)
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨algebraMap k Fk c, A_const h0 hc, 1, A_one h0, one_ne_zero, by simp⟩

theorem mem_descentField_of_mem_generatedRing (F₀ : Subfield Fk) (hW : ∀ j, W j ∈ fK L F₀) {f : Fk} (hf : f ∈ A L W) :
    f ∈ fK L F₀ := by
  obtain ⟨M, c, hc, rfl⟩ := hf
  refine sum_mem fun l _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (Subfield.subset_closure (Or.inl ⟨c l, hc l, rfl⟩)) (hW l)

end PadicSections.G.FractionField₂
