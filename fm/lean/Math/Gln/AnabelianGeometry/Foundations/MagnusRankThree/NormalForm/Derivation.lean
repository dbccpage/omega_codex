import Gln.AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.Filtration

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration

theorem leibniz_single_word {X : Type} [Fintype X] (M : Matrix X X ℤ) (e : List X) (c : ℤ) :
    s3leib M (Finsupp.single e c) =
      ∑ k : Fin e.length, ∑ b : X, Finsupp.single (e.set k b) (c * M b (e.get k)) := by
  simp [s3leib, Finset.smul_sum, Finsupp.smul_single]

theorem leibniz_add_matrix {X : Type} [Fintype X] (M M' : Matrix X X ℤ) (f : IntWordComb X) :
    s3leib (M + M') f = s3leib M f + s3leib M' f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => rw [map_add, map_add, map_add, hf, hf']; abel
  | single e c =>
    simp only [leibniz_single_word, Matrix.add_apply, mul_add, Finsupp.single_add,
      Finset.sum_add_distrib]

theorem leibniz_smul_matrix {X : Type} [Fintype X] (c : ℤ) (M : Matrix X X ℤ) (f : IntWordComb X) :
    s3leib (c • M) f = c • s3leib M f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => rw [map_add, map_add, hf, hf', smul_add]
  | single e c' =>
    simp only [leibniz_single_word, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum,
      Finsupp.smul_single]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring_nf

theorem leibniz_eq_sum_support {X : Type} [Fintype X] (M : Matrix X X ℤ) (f : IntWordComb X) :
    s3leib M f = ∑ e ∈ f.support, ∑ k : Fin e.length, ∑ b : X,
      Finsupp.single (e.set k b) (f e * M b (e.get k)) := by
  simp [s3leib, Finsupp.sum, Finset.smul_sum, Finsupp.smul_single]

theorem leibniz_mem_wordWeightFiltration {X : Type} [Fintype X] (p w n : ℕ) (M : Matrix X X ℤ) (f : IntWordComb X)
    (hf : f ∈ WordWeightFiltration p (fun _ : X => w) n) : s3leib M f ∈ WordWeightFiltration p (fun _ : X => w) n := by
  classical
  rw [mem_wordWeightFiltration_iff] at hf
  rw [leibniz_eq_sum_support]
  refine AddSubgroup.sum_mem _ fun e _ => AddSubgroup.sum_mem _ fun k _ =>
    AddSubgroup.sum_mem _ fun b _ => ?_
  rw [mem_wordWeightFiltration_iff]; intro l
  rw [Finsupp.single_apply]
  split_ifs with h
  · subst h
    have ha := hf e
    rw [listWeight_const] at ha ⊢
    rw [List.length_set]
    exact Dvd.dvd.mul_right ha _
  · exact dvd_zero _

theorem homogeneous_leibniz {X : Type} [Fintype X] (d : ℕ) (M : Matrix X X ℤ) (f : IntWordComb X)
    (hf : M3Homog d f) : M3Homog d (s3leib M f) := by
  intro l hl
  rw [Finsupp.mem_support_iff, leibniz_eq_sum_support] at hl
  simp only [Finsupp.finsetSum_apply] at hl
  obtain ⟨e, he, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
  obtain ⟨k, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨b, -, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  have := (Finsupp.single_apply_ne_zero.mp h3).1
  rw [this, List.length_set]
  exact hf e he

end MagnusRankThree
end PadicSections
