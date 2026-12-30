import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.Statement

noncomputable section

open Classical

namespace PadicSections.G.LinearCombinations

open PadicSections.G.ConstantFieldDescentStatement

variable {K k Fk : Type} [Field K] [Field k] [Algebra K k] [Field Fk] [Algebra k Fk]

def A (L : IntermediateField K k) (W : ℕ → Fk) : Set Fk :=
  {f | ∃ (M : ℕ) (c : ℕ → k), (∀ l, c l ∈ L) ∧ f = ∑ l ∈ Finset.range M, c l • W l}

variable {L : IntermediateField K k} {W : ℕ → Fk}

theorem A_pad {f : Fk} (hf : f ∈ A L W) (M' : ℕ) : ∃ M, M' ≤ M ∧ ∃ c : ℕ → k, (∀ l, c l ∈ L) ∧
    f = ∑ l ∈ Finset.range M, c l • W l := by
  obtain ⟨M, c, hc, rfl⟩ := hf
  refine ⟨max M M', le_max_right _ _, fun l => if l < M then c l else 0, fun l => ?_, ?_⟩
  · beta_reduce
    split_ifs
    · exact hc l
    · exact zero_mem _
  · rw [← Finset.sum_range_add_sum_Ico _ (le_max_left M M')]
    have h2 : ∑ l ∈ Finset.Ico M (max M M'), (if l < M then c l else 0) • W l = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_Ico] at hl
      rw [if_neg (by omega), zero_smul]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    simp only [if_pos hl]

theorem A_zero : (0 : Fk) ∈ A L W := ⟨0, 0, fun _ => zero_mem _, by simp⟩

theorem A_add {f g : Fk} (hf : f ∈ A L W) (hg : g ∈ A L W) : f + g ∈ A L W := by
  obtain ⟨M, -, c, hc, rfl⟩ := A_pad hf 0
  obtain ⟨M', hM', d, hd, rfl⟩ := A_pad hg M
  obtain ⟨M'', hM'', c', hc', he⟩ := A_pad (L := L) (W := W) ⟨M, c, hc, rfl⟩ M'
  refine ⟨M'', fun l => c' l + (if l < M' then d l else 0), fun l => add_mem (hc' l) ?_, ?_⟩
  · split_ifs
    · exact hd l
    · exact zero_mem _
  · rw [he]
    simp only [add_smul, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_range_add_sum_Ico _ hM'']
    have h2 : ∑ l ∈ Finset.Ico M' M'', (if l < M' then d l else 0) • W l = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_Ico] at hl
      rw [if_neg (by omega), zero_smul]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [if_pos hl]

theorem A_smul {a : k} (ha : a ∈ L) {f : Fk} (hf : f ∈ A L W) : a • f ∈ A L W := by
  obtain ⟨M, c, hc, rfl⟩ := hf
  refine ⟨M, fun l => a * c l, fun l => mul_mem ha (hc l), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_smul]

theorem A_W (j : ℕ) : W j ∈ A L W := by
  refine ⟨j + 1, fun l => if l = j then 1 else 0, fun l => ?_, ?_⟩
  · beta_reduce
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp only [if_neg hb, zero_smul]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_self j)) h

theorem A_sum {ι : Type} (s : Finset ι) (f : ι → Fk) (hf : ∀ i ∈ s, f i ∈ A L W) :
    ∑ i ∈ s, f i ∈ A L W := by
  induction s using Finset.induction_on with
  | empty => simpa using A_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact A_add (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem A_mul (hm : ∀ i j, W i * W j ∈ A L W) {f g : Fk} (hf : f ∈ A L W) (hg : g ∈ A L W) :
    f * g ∈ A L W := by
  obtain ⟨M, c, hc, rfl⟩ := hf
  obtain ⟨M', d, hd, rfl⟩ := hg
  rw [Finset.sum_mul]
  refine A_sum _ _ fun l _ => ?_
  rw [Finset.mul_sum]
  refine A_sum _ _ fun m _ => ?_
  rw [smul_mul_smul_comm]
  exact A_smul (mul_mem (hc l) (hd m)) (hm l m)

end PadicSections.G.LinearCombinations
