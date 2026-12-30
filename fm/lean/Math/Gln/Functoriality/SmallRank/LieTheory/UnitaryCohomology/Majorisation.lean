import Mathlib
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
def RealMajorisation : Prop := ∀ (N : ℕ) (C B : ℝ), ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = N →
  ∀ (k : ℝ), 1 ≤ k → ∀ (a : ℝ) (e : ι ≃ Fin N) (x : ι → ℝ),
  (∀ J : Finset ι, ∃ I : Finset ι, I.card = J.card ∧ ∑ i ∈ J, x i ≤ ∑ i ∈ I, (a + k * (e i : ℕ)) + C) →
  ∑ i, x i = ∑ i, (a + k * (e i : ℕ)) →
  ∑ i, (a + k * (e i : ℕ)) ^ 2 ≤ ∑ i, x i ^ 2 + B * k →
  ∃ w : ι ≃ ι, ∀ i, (x i - (a + k * (e (w i) : ℕ))) ^ 2 ≤ K * k
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Finset
namespace UnitaryBaseChange.UnitaryModuleCohomology.RealMajorisation₂
theorem abel (u d : ℕ → ℝ) (C : ℝ) (n : ℕ) (hu : ∀ j < n, u j ≤ u (j + 1)) (hd : ∀ m ≤ n, -C ≤ ∑ j ∈ range m, d j) :
    ∑ j ∈ range (n + 1), u j * d j ≤ u n * ∑ j ∈ range (n + 1), d j + C * (u n - u 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := ih (fun j h => hu j (by omega)) fun m h => hd m (by omega)
    have b := mul_le_mul_of_nonneg_left (hd (n + 1) le_rfl) (sub_nonneg.2 (hu n (by omega)))
    rw [sum_range_succ _ (n + 1), sum_range_succ d (n + 1)]
    nlinarith
theorem low {N : ℕ} (I : Finset (Fin N)) : ∑ j ∈ range I.card, (j : ℝ) ≤ ∑ i ∈ I, ((i : ℕ) : ℝ) := by
  have inj : Function.Injective fun i : Fin N => ((i : ℕ) : ℤ) := fun a b h => Fin.ext (by simpa using h)
  have := Finset.sum_range_le_sum (s := I.image fun i : Fin N => ((i : ℕ) : ℤ)) (c := 0) (by simp)
  rw [card_image_of_injective _ inj, sum_image fun a _ b _ h => inj h] at this
  simp only [zero_add] at this
  have := Int.cast_le (R := ℝ).2 this
  simpa using this
theorem maj : RealMajorisation := by
  intro N C B
  refine ⟨|B| + 2 * |C| * (N + 2 * |C|), fun ι _ _ hN k hk a e x h1 h2 h3 => ?_⟩
  let σ := Tuple.sort (x ∘ e.symm)
  have mono := Tuple.monotone_sort (x ∘ e.symm)
  let q : Fin N ≃ ι := σ.trans e.symm
  refine ⟨q.symm.trans e.symm, fun i => ?_⟩
  obtain ⟨i, rfl⟩ := q.surjective i
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i.2; omega⟩
  let z : ℕ → ℝ := fun j => if h : j < n + 1 then x (q ⟨j, h⟩) else 0
  let d : ℕ → ℝ := fun j => z j - (a + k * j)
  have zq : ∀ j : Fin (n + 1), z j = x (q j) := fun j => dif_pos j.2
  have S : ∀ f : ℝ → ℝ, ∑ i, f (x i) = ∑ j ∈ range (n + 1), f (z j) := fun f => by
    rw [← q.sum_comp, ← Fin.sum_univ_eq_sum_range (fun j => f (z j))]; simp [zq]
  have S' : ∀ f : ℝ → ℝ, ∑ i, f (a + k * (e i : ℕ)) = ∑ j ∈ range (n + 1), f (a + k * j) := fun f => by
    rw [e.sum_comp fun j => f (a + k * (j : ℕ)), ← Fin.sum_univ_eq_sum_range (fun j => f (a + k * j))]
  have tot : ∑ j ∈ range (n + 1), d j = 0 := by
    rw [sum_sub_distrib, ← S fun t => t, ← S' fun t => t]; exact sub_eq_zero.2 h2
  have head : ∀ m ≤ n + 1, -|C| ≤ ∑ j ∈ range m, d j := fun m hm => by
    let J : Finset ι := (univ.filter fun j : Fin (n + 1) => (j : ℕ) < m).map q.toEmbedding
    have cJ : J.card = m := by rw [card_map, Fin.card_filter_val_lt]; omega
    have sJ : ∑ i ∈ J, x i = ∑ j ∈ range m, z j := by
      rw [sum_map, sum_filter, show range m = (range (n + 1)).filter (· < m) by ext; simp; omega, sum_filter,
        ← Fin.sum_univ_eq_sum_range (fun j => if j < m then z j else 0)]
      simp [zq]
    obtain ⟨I, cI, hI⟩ := h1 Jᶜ
    have c2 : (Iᶜ.map e.toEmbedding).card = m := by
      have := card_le_univ J
      rw [card_map, card_compl, cI, card_compl, cJ]; omega
    have l := low (Iᶜ.map e.toEmbedding)
    rw [c2, sum_map] at l
    have e1 := sum_add_sum_compl J x
    have e2 := sum_add_sum_compl I fun i => a + k * (e i : ℕ)
    have e3 : ∑ i ∈ Iᶜ, (a + k * (e i : ℕ)) = m * a + k * ∑ i ∈ Iᶜ, ((e i : ℕ) : ℝ) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, ← card_map e.toEmbedding, c2, nsmul_eq_mul]
    have e4 : ∑ j ∈ range m, d j = ∑ j ∈ range m, z j - (m * a + k * ∑ j ∈ range m, (j : ℝ)) := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    have l' := mul_le_mul_of_nonneg_left l (by linarith : 0 ≤ k)
    simp only [Equiv.coe_toEmbedding] at l'
    have := le_abs_self C
    linarith
  have A := abel z d |C| n (fun j h => by
    have := mono (show (⟨j, by omega⟩ : Fin (n + 1)) ≤ ⟨j + 1, by omega⟩ by simp [Fin.le_def])
    simp only [z, dif_pos (show j < n + 1 by omega), dif_pos (show j + 1 < n + 1 by omega)]
    exact this) fun m h => head m (by omega)
  have r0 := head 1 (by omega)
  have r1 := head n (by omega)
  rw [tot] at A
  rw [sum_range_succ] at tot
  simp only [sum_range_one, d, Nat.cast_zero] at r0
  have dn : d n = z n - (a + k * n) := rfl
  have sq : ∑ j ∈ range (n + 1), d j ^ 2 = 2 * ∑ j ∈ range (n + 1), z j * d j -
      (∑ j ∈ range (n + 1), z j ^ 2 - ∑ j ∈ range (n + 1), (a + k * j) ^ 2) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by simp only [d]; ring
  rw [S (· ^ 2), S' (· ^ 2)] at h3
  have one : d i ^ 2 ≤ ∑ j ∈ range (n + 1), d j ^ 2 :=
    single_le_sum (f := fun j => d j ^ 2) (fun j _ => sq_nonneg _) (mem_range.2 i.2)
  have g : (x (q i) - (a + k * (e ((q.symm.trans e.symm) (q i)) : ℕ))) = d i := by simp [d, zq]
  have c0 := abs_nonneg C
  have rg : |C| * (z n - z 0) ≤ |C| * (k * (n + 1) + 2 * |C| * k) :=
    mul_le_mul_of_nonneg_left (by nlinarith) c0
  have := mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith : 0 ≤ k)
  rw [g]; push_cast; nlinarith
end UnitaryBaseChange.UnitaryModuleCohomology.RealMajorisation₂
end
