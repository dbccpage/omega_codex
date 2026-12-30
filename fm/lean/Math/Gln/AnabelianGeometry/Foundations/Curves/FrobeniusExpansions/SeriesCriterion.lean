import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

noncomputable section

namespace PadicSections
namespace G
namespace TwistSeriesSums
open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem vc (V : HPlace k F) (c : k) : V.1.valuation (algebraMap k F c) ≤ 1 :=
  (V.1.valuation_le_one_iff _).2 (V.2.1 c)

theorem zero (V : HPlace k F) (T : F) : IsSer V T 0 (fun _ => 0) := by
  intro n; simp

theorem add {V : HPlace k F} {T f g : F} {a b : ℕ → k} (ha : IsSer V T f a)
    (hb : IsSer V T g b) : IsSer V T (f + g) (fun i => a i + b i) := by
  intro n
  have e : f + g - ∑ i ∈ Finset.range n, algebraMap k F (a i + b i) * T ^ i =
      (f - ∑ i ∈ Finset.range n, algebraMap k F (a i) * T ^ i) +
      (g - ∑ i ∈ Finset.range n, algebraMap k F (b i) * T ^ i) := by
    simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
  rw [e]
  exact (V.1.valuation.map_add _ _).trans (max_le (ha n) (hb n))

theorem sub {V : HPlace k F} {T f g : F} {a b : ℕ → k} (ha : IsSer V T f a)
    (hb : IsSer V T g b) : IsSer V T (f - g) (fun i => a i - b i) := by
  intro n
  have e : f - g - ∑ i ∈ Finset.range n, algebraMap k F (a i - b i) * T ^ i =
      (f - ∑ i ∈ Finset.range n, algebraMap k F (a i) * T ^ i) -
      (g - ∑ i ∈ Finset.range n, algebraMap k F (b i) * T ^ i) := by
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]; ring
  rw [e]
  exact (V.1.valuation.map_sub _ _).trans (max_le (ha n) (hb n))

theorem isSeries_const_mul {V : HPlace k F} {T f : F} {a : ℕ → k} (c : k) (ha : IsSer V T f a) :
    IsSer V T (algebraMap k F c * f) (fun i => c * a i) := by
  intro n
  have e : algebraMap k F c * f - ∑ i ∈ Finset.range n, algebraMap k F (c * a i) * T ^ i =
      algebraMap k F c * (f - ∑ i ∈ Finset.range n, algebraMap k F (a i) * T ^ i) := by
    rw [mul_sub, Finset.mul_sum]; congr 1
    apply Finset.sum_congr rfl; intro i _; rw [map_mul]; ring
  rw [e, map_mul]
  exact (mul_le_of_le_one_left' (vc V c)).trans (ha n)

theorem sum {ι : Type} (s : Finset ι) {V : HPlace k F} {T : F} (f : ι → F) (a : ι → ℕ → k)
    (h : ∀ i ∈ s, IsSer V T (f i) (a i)) :
    IsSer V T (∑ i ∈ s, f i) (fun n => ∑ i ∈ s, a i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero V T
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact add (h x (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem of_cof {V : HPlace k F} {T f : F} {a : ℕ → k} (hT : V.1.valuation T ≤ 1)
    (h : ∀ N, ∃ M, N ≤ M ∧ V.1.valuation (f - ∑ i ∈ Finset.range M, algebraMap k F (a i) * T ^ i)
      ≤ V.1.valuation T ^ M) : IsSer V T f a := by
  intro N
  obtain ⟨M, hNM, hM⟩ := h N
  have e : f - ∑ i ∈ Finset.range N, algebraMap k F (a i) * T ^ i =
      (f - ∑ i ∈ Finset.range M, algebraMap k F (a i) * T ^ i) +
      ∑ i ∈ Finset.Ico N M, algebraMap k F (a i) * T ^ i := by
    rw [← Finset.sum_range_add_sum_Ico _ hNM]; ring
  rw [e]
  refine (V.1.valuation.map_add _ _).trans (max_le (hM.trans (pow_le_pow_right_of_le_one' hT hNM)) ?_)
  refine V.1.valuation.map_sum_le fun i hi => ?_
  rw [map_mul, map_pow]
  exact (mul_le_of_le_one_left' (vc V _)).trans
    (pow_le_pow_right_of_le_one' hT (Finset.mem_Ico.1 hi).1)

end TwistSeriesSums
end G
end PadicSections
