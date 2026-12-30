import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.CharacteristicClass.RealisationPoints
noncomputable section
namespace ArtinAllFields.ComplexKTheory.Moment
open Finset

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] (P : ℝ → ℂ) (t : stdSimplex ℝ ι)

def dl (i : ι) : ℂ := P (∑ j with j ≤ i, t j) - P (∑ j with j < i, t j)

theorem sum_dl_of_lowerSet (S : Finset ι) (hS : ∀ i ∈ S, ∀ j ≤ i, j ∈ S) : ∑ i ∈ S, dl P t i = P (∑ i ∈ S, t i) - P 0 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S h ih =>
    have h0 := hS a (by simp)
    have h1 : univ.filter (· ≤ a) = insert a S := by ext; grind
    have h2 : univ.filter (· < a) = S := by ext j; have := h0 j; grind
    rw [sum_insert fun ha => (h a ha).false, ih, dl, h1, h2]
    · ring
    · rw [← h2]; simpa using fun i hi j (hj : j ≤ i) => hj.trans_lt hi

theorem increment_stdSimplex_map {f : ι → κ} (hf : Monotone f) (j : κ) : dl P (stdSimplex.map f t) j = ∑ i with f i = j, dl P t i := by
  have h (S : Finset κ) : ∑ j ∈ S, stdSimplex.map f t j = ∑ i with f i ∈ S, t i := by
    simp only [RealisationPoints.map_apply]; rw [sum_comm, sum_filter]; simp
  have h1 := sum_dl_of_lowerSet P t {i | f i ≤ j} (by simpa using fun i hi k (hk : k ≤ i) => (hf hk).trans hi)
  have h2 := sum_dl_of_lowerSet P t {i | f i < j} (by simpa using fun i hi k (hk : k ≤ i) => (hf hk).trans_lt hi)
  have h3 : ∑ i with f i ≤ j, dl P t i = ∑ i with f i < j, dl P t i + ∑ i with f i = j, dl P t i := by
    rw [← sum_union (disjoint_filter.2 fun _ _ h => ne_of_lt h), ← filter_or]; simp only [le_iff_lt_or_eq]
  rw [dl, h, h]
  simp only [mem_filter, mem_univ, true_and]
  linear_combination h3 - h1 + h2

theorem dl_eq_zero_of_apply_eq_zero {i : ι} (h : t i = 0) : dl P t i = 0 := by
  rw [dl, sum_subset (s₁ := {j | j < i}) (s₂ := {j | j ≤ i}) (by intro j; grind) (by grind), sub_self]

theorem continuous_dl_pow (k : ℕ) (i : ι) : Continuous fun t => dl (fun x => (x : ℂ) ^ k) t i := by
  have (S : Finset ι) := (Complex.continuous_ofReal.comp (continuous_finset_sum S fun i _ => RealisationPoints.continuous_coord i)).pow k
  exact (this _).sub (this _)

def stepFunctionMoment (k : ℕ) (w : ι → ℂ) (t : stdSimplex ℝ ι) : ℂ := ∑ i, w i * dl (fun x => (x : ℂ) ^ k) t i

theorem continuous_moment₂ (k : ℕ) (w : ι → ℂ) : Continuous (stepFunctionMoment k w) :=
  continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_dl_pow k i)

theorem stepFunctionMoment_map (k : ℕ) (f : ι →o κ) {w : κ → ℂ} {v : ι → ℂ} {c : ℂ} (h : ∀ i, v i * c = w (f i)) :
    stepFunctionMoment k w (stdSimplex.map f t) = c * stepFunctionMoment k v t := by
  simp only [stepFunctionMoment, increment_stdSimplex_map _ _ f.monotone, mul_sum]
  rw [← sum_fiberwise univ f]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i hi => by rw [← (mem_filter.1 hi).2, ← h]; ring

open Polynomial in
theorem exists_moment_ne_zero (w : ι → ℂ) (hw : ∀ i, w i ≠ 0) : ∃ k ≤ Fintype.card ι, stepFunctionMoment k w t ≠ 0 := by
  obtain ⟨n, e, s, he, hs, rfl⟩ := RealisationPoints.exists_interior t
  by_contra! H
  simp only [stepFunctionMoment_map s _ e fun i => mul_one (w (e i)), one_mul] at H
  obtain ⟨Q, hd, hQ⟩ : ∃ Q : ℂ[X], Q.natDegree ≤ Fintype.card ι ∧ ∀ x : ℝ, Q.eval ↑x = 0 ↔ ∃ i, x = ∑ j with j ≤ i, s j := by
    refine ⟨∏ i, (X - C ((∑ j with j ≤ i, s j : ℝ) : ℂ)), ?_, fun x => ?_⟩
    · rw [natDegree_finset_prod_X_sub_C_eq_card]; exact Fintype.card_le_of_injective _ he.injective
    · simp only [eval_prod, prod_eq_zero_iff, eval_sub, eval_X, eval_C, sub_eq_zero, Complex.ofReal_inj, mem_univ, true_and]
  have h : ∑ i, w (e i) * dl (fun x => Q.eval ↑x) s i = ∑ k ∈ range (Q.natDegree + 1), Q.coeff k * stepFunctionMoment k (fun i => w (e i)) s := by
    simp only [stepFunctionMoment, dl, eval_eq_sum_range, ← sum_sub_distrib, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  replace h := h.trans (sum_eq_zero fun k hk => by rw [H k ((mem_range_succ_iff.1 hk).trans hd), mul_zero])
  rw [Fin.sum_univ_succ, sum_eq_zero, dl, (hQ _).2 ⟨0, rfl⟩] at h
  · obtain ⟨i, hi⟩ := (hQ 0).1 (by simpa [hw] using h)
    exact hi.not_lt (sum_pos (fun j _ => hs j) ⟨i, by simp⟩)
  · intro i _
    rw [dl, (hQ _).2 ⟨i.succ, rfl⟩, (hQ _).2 ⟨i.castSucc, by simp only [Fin.le_castSucc_iff]⟩]; simp

end ArtinAllFields.ComplexKTheory.Moment
