import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.WhittakerValue
open Polynomial Filter
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalPolynomialCurve
open GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SphericalVectors

lemma prod_zpow_eq_zpow_sum₂₀ {ι : Type*} (s : Finset ι) (T : ℂ) (hT : T ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, T ^ f i = T ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hT]

def tl {n : ℕ} (l : Fin n → ℤ) (m : ℕ) : ℤ := ∑ i : Fin n with m ≤ i.val, l i

lemma tl_eq_add_tl_succ {n : ℕ} (l : Fin n → ℤ) (i : Fin n) : tl l i.val = l i + tl l (i.val + 1) := by
  unfold tl
  have : (Finset.univ.filter fun j : Fin n => i.val ≤ j.val)
      = insert i (Finset.univ.filter fun j : Fin n => i.val + 1 ≤ j.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [this, Finset.sum_insert (by simp)]

lemma sum_index_mul_eq_sum_tails {n : ℕ} (l : Fin n → ℤ) : ∑ i : Fin n, (i.val : ℤ) * l i = ∑ m ∈ Finset.range n, tl l (m + 1) := by
  unfold tl
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const]
  have : (Finset.range n).filter (fun m => m + 1 ≤ i.val) = Finset.range i.val := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    have := i.2
    omega
  rw [this, Finset.card_range]
  simp

lemma epos {n : ℕ} (l : Fin n → ℤ) (h0 : l ≠ 0) (hs : ∑ i, l i = 0)
    (ht : ∀ m : ℕ, ∑ i : Fin n with m ≤ i.val, l i ≤ 0) : 1 ≤ -∑ i : Fin n, (i.val : ℤ) * l i := by
  rw [sum_index_mul_eq_sum_tails]
  have hle : ∀ m ∈ Finset.range n, tl l (m + 1) ≤ 0 := fun m _ => ht (m + 1)
  by_contra hc
  have hz : ∑ m ∈ Finset.range n, tl l (m + 1) = 0 := by
    have := Finset.sum_nonpos hle
    omega
  have hall := (Finset.sum_eq_zero_iff_of_nonpos hle).1 hz
  have h00 : tl l 0 = 0 := by unfold tl; simpa using hs
  have hany : ∀ m : ℕ, m ≤ n → tl l m = 0 := by
    intro m hm
    rcases m with _ | m
    · exact h00
    · exact hall m (Finset.mem_range.2 hm)
  apply h0
  funext i
  have := tl_eq_add_tl_succ l i
  rw [hany _ i.2.le, hany _ i.2] at this
  simpa using this.symm

theorem main : St_curve := by
  rintro n Ω K₀ ⟨s, a, hΩ, hs⟩
  refine ⟨fun β hβ z hz => ?_, fun x hx => ?_⟩
  · have hβ' : (fun i => z * β i) ∈ Tor n := fun i => mul_ne_zero hz (hβ i)
    rw [hΩ _ hβ', hΩ _ hβ]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    congr 1
    simp_rw [mul_zpow]
    rw [Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum₂₀ _ z hz, (hs l hl).2.1]
    simp
  · refine ⟨C K₀ + ∑ l ∈ s, C (a l * ∏ i, x i ^ l i) * X ^ (-∑ i : Fin n, (i.val : ℤ) * l i).toNat, ?_, ?_⟩
    · simp only [eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X]
      rw [Finset.sum_eq_zero, add_zero]
      intro l hl
      have := epos l (hs l hl).1 (hs l hl).2.1 (hs l hl).2.2
      rw [zero_pow (by omega), mul_zero]
    · intro T hT
      have hβ' : (fun i : Fin n => x i * T ^ (-(i.val : ℤ))) ∈ Tor n :=
        fun i => mul_ne_zero (hx i) (zpow_ne_zero _ hT)
      rw [hΩ _ hβ']
      simp only [eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      have := epos l (hs l hl).1 (hs l hl).2.1 (hs l hl).2.2
      rw [mul_assoc]
      congr 1
      simp_rw [mul_zpow, ← zpow_mul]
      rw [Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum₂₀ _ T hT]
      congr 1
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      congr 1
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring

end GeneralLinearForms.Proofs₂.SphericalPolynomialCurve
