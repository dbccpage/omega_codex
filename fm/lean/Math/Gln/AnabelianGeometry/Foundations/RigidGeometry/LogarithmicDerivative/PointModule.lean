import Mathlib
noncomputable section
namespace PadicSections.G.LocalCurveModels
section
variable {K : Type} [CommRing K] (A : Subring K) (δ : K →+ K) (hmul : ∀ x y, δ (x * y) = x * δ y + y * δ x)
include hmul

theorem leibniz_map_one_eq_zero : δ 1 = 0 := by
  have := hmul 1 1
  simp only [one_mul] at this
  linear_combination -this

theorem sum_mul_derivation_sub_mem (hA : ∀ x ∈ A, δ x ∈ A) {ι ι' : Type} [Fintype ι] [Fintype ι'] (m n : ι → K) (m' n' : ι' → K) (a : ι' → ι → K)
    (haA : ∀ l k, a l k ∈ A) (hm' : ∀ l, m' l = ∑ k, a l k * m k) (h1 : ∑ k, n k * m k = 1) (h1' : ∑ l, n' l * m' l = 1)
    (hnm : ∀ j k, n j * m k ∈ A) (hn'm : ∀ l k, n' l * m k ∈ A) :
    ∑ l, n' l * δ (m' l) - ∑ k, n k * δ (m k) ∈ A := by
  set b : ι → K := fun k => ∑ l, n' l * a l k with hb
  have hbm : ∑ k, b k * m k = 1 := by
    rw [← h1']
    simp only [hb, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hm', Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e1 : ∑ l, n' l * δ (m' l) = ∑ k, b k * δ (m k) + ∑ l, ∑ k, n' l * m k * δ (a l k) := by
    simp only [hm', map_sum, hmul, Finset.mul_sum, mul_add, Finset.sum_add_distrib, hb, Finset.sum_mul]
    congr 1
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∑ k, ∑ j, b k * m j * δ (n j * m k) = ∑ k, b k * δ (m k) + ∑ j, m j * δ (n j) := by
    simp only [hmul, mul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      calc ∑ j, b k * m j * (n j * δ (m k)) = b k * δ (m k) * ∑ j, n j * m j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = b k * δ (m k) := by rw [h1, mul_one]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← one_mul (m j * δ (n j)), ← hbm, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
  have e3 : ∑ j, n j * δ (m j) = -∑ j, m j * δ (n j) := by
    have := congrArg δ h1
    rw [map_sum, leibniz_map_one_eq_zero δ hmul] at this
    simp only [hmul, Finset.sum_add_distrib] at this
    linear_combination this
  have : ∑ l, n' l * δ (m' l) - ∑ k, n k * δ (m k) = ∑ k, ∑ j, b k * m j * δ (n j * m k) + ∑ l, ∑ k, n' l * m k * δ (a l k) := by
    rw [e1, e2, e3]; ring
  rw [this]
  refine A.add_mem (A.sum_mem fun k _ => A.sum_mem fun j _ => A.mul_mem ?_ (hA _ (hnm j k)))
    (A.sum_mem fun l _ => A.sum_mem fun k _ => A.mul_mem (hn'm l k) (hA _ (haA l k)))
  simp only [hb, Finset.sum_mul]
  exact A.sum_mem fun l _ => by rw [show n' l * a l k * m j = a l k * (n' l * m j) by ring]; exact A.mul_mem (haA l k) (hn'm l j)

theorem sum_mul_derivation_prod {ι ι' : Type} [Fintype ι] [Fintype ι'] (m n : ι → K) (m' n' : ι' → K) (h1 : ∑ k, n k * m k = 1)
    (h1' : ∑ l, n' l * m' l = 1) :
    ∑ p : ι × ι', (n p.1 * n' p.2) * δ (m p.1 * m' p.2) = ∑ k, n k * δ (m k) + ∑ l, n' l * δ (m' l) := by
  rw [Fintype.sum_prod_type]
  simp only [hmul, mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    calc ∑ l, n k * n' l * (m' l * δ (m k)) = n k * δ (m k) * ∑ l, n' l * m' l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      _ = n k * δ (m k) := by rw [h1', mul_one]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    calc ∑ k, n k * n' l * (m k * δ (m' l)) = n' l * δ (m' l) * ∑ k, n k * m k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = n' l * δ (m' l) := by rw [h1, mul_one]

theorem sum_mul_derivation_scale {ι : Type} [Fintype ι] (m n : ι → K) (h1 : ∑ k, n k * m k = 1) (α αi : K) (hα : α * αi = 1) :
    ∑ k, (n k * αi) * δ (α * m k) = αi * δ α + ∑ k, n k * δ (m k) := by
  simp only [hmul, mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · calc ∑ k, n k * αi * (m k * δ α) = αi * δ α * ∑ k, n k * m k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = αi * δ α := by rw [h1, mul_one]
  · exact Finset.sum_congr rfl fun k _ => by linear_combination (n k * δ (m k)) * hα

theorem point_module_inverse_family (X Y x y v z t2 la : K) (hv : (X - x) * v = 1) (hz : y * z = 1) (ht : 2 * t2 = 1)
    (hY : Y ^ 2 = X * (X - 1) * (X - la)) (hy : y ^ 2 = x * (x - 1) * (x - la)) (hX : X ∈ A) (hYA : Y ∈ A) (hx : x ∈ A)
    (hyA : y ∈ A) (hzA : z ∈ A) (htA : t2 ∈ A) (hlA : la ∈ A) :
    (∑ k, ![-(Y - y) * t2 * z, (X - x) * t2 * z] k * ![1, (Y + y) * v] k = 1) ∧
    (∀ j k, ![-(Y - y) * t2 * z, (X - x) * t2 * z] j * ![1, (Y + y) * v] k ∈ A) ∧
    (δ X = 0 → δ Y = 0 → ∑ k, ![-(Y - y) * t2 * z, (X - x) * t2 * z] k * δ (![1, (Y + y) * v] k) =
      t2 * z * δ y + t2 * z * δ x * ((Y + y) * v)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (t2 * z * (Y + y)) * hv + 2 * t2 * hz + ht
  · have hq : -(Y - y) * t2 * z * ((Y + y) * v) = -(t2 * z * (X ^ 2 + X * x + x ^ 2 - (1 + la) * (X + x) + la)) := by
      linear_combination (-(t2 * z * v)) * hY + (t2 * z * v) * hy - (t2 * z * (X ^ 2 + X * x + x ^ 2 - (1 + la) * (X + x) + la)) * hv
    intro j k
    fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    · exact A.mul_mem (A.mul_mem (A.neg_mem (A.sub_mem hYA hyA)) htA) hzA
    · rw [hq]
      exact A.neg_mem (A.mul_mem (A.mul_mem htA hzA) (A.add_mem (A.sub_mem (A.add_mem (A.add_mem (A.pow_mem hX 2) (A.mul_mem hX hx)) (A.pow_mem hx 2)) (A.mul_mem (A.add_mem A.one_mem hlA) (A.add_mem hX hx))) hlA))
    · exact A.mul_mem (A.mul_mem (A.sub_mem hX hx) htA) hzA
    · rw [show (X - x) * t2 * z * ((Y + y) * v) = t2 * z * (Y + y) by linear_combination (t2 * z * (Y + y)) * hv]
      exact A.mul_mem (A.mul_mem htA hzA) (A.add_mem hYA hyA)
  · intro hX0 hY0
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, leibniz_map_one_eq_zero δ hmul, mul_zero, zero_add]
    have hdv : (X - x) * δ v = v * δ x := by
      have := congrArg δ hv
      rw [hmul, leibniz_map_one_eq_zero δ hmul, map_sub, hX0] at this
      linear_combination this
    rw [hmul, map_add, hY0, zero_add]
    linear_combination (t2 * z * (Y + y)) * hdv + (t2 * z * δ y) * hv
end
end PadicSections.G.LocalCurveModels
