import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.UnipotentConvergence

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TelescopingExponentProduct₂

theorem tel : ∀ (n : ℕ) (s e D : Fin (n + 1) → ℝ), (∀ i, 0 < D i) → D (Fin.last n) = s (Fin.last n) →
    (∀ j : Fin n, D j.castSucc = s j.castSucc * D j.succ) →
    ∏ i, s i ^ e i = D 0 ^ e 0 * ∏ j : Fin n, D j.succ ^ (e j.succ - e j.castSucc) := by
  intro n
  induction n with
  | zero => intro s e D _ h _; simp at h ⊢; rw [h]
  | succ n ih =>
    intro s e D hD hl hr
    have h := ih (fun i => s i.succ) (fun i => e i.succ) (fun i => D i.succ) (fun i => hD _)
      (by simpa [Fin.succ_last] using hl) (fun j => by show D j.castSucc.succ = s j.castSucc.succ * _; rw [Fin.succ_castSucc]; exact hr j.succ)
    rw [Fin.prod_univ_succ, h, Fin.prod_univ_succ (f := fun j : Fin (n + 1) => D j.succ ^ (e j.succ - e j.castSucc))]
    have h0 : s 0 = D 0 / D (Fin.succ 0) := by
      have := hr 0
      rw [Fin.castSucc_zero] at this
      rw [this, mul_div_assoc, div_self (hD _).ne', mul_one]
    rw [h0, Real.div_rpow (hD _).le (hD _).le, Fin.castSucc_zero, Real.rpow_sub (hD _)]
    simp only [Fin.succ_castSucc]
    have := (Real.rpow_pos_of_pos (hD (Fin.succ 0)) (e 0)).ne'
    field_simp

theorem sum_range_ite_le_sub_telescope (U : ℕ → ℝ) (j m : ℕ) (h : j ≤ m) : ∑ k ∈ Finset.range m, (if j ≤ k then U (k + 1) - U k else 0) = U m - U j := by
  induction m, h using Nat.le_induction with
  | base => rw [sub_self]; exact Finset.sum_eq_zero fun k hk => if_neg (by have := Finset.mem_range.1 hk; omega)
  | succ m hm ih => rw [Finset.sum_range_succ, ih, if_pos hm]; ring

theorem sum_telescope_ge_index (n : ℕ) (U : ℕ → ℝ) (j : Fin n) : ∑ k : {k : Fin n // j ≤ k}, (U (k.1.val + 1) - U k.1.val) = U n - U j.val := by
  rw [← sum_range_ite_le_sub_telescope U j.val n j.2.le, ← Fin.sum_univ_eq_sum_range (fun k => if j.val ≤ k then U (k + 1) - U k else 0) n,
    ← Finset.sum_filter, ← Finset.sum_subtype (p := fun k : Fin n => j ≤ k) (Finset.univ.filter fun k : Fin n => j.val ≤ k.val) (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl) (fun k => U (k.val + 1) - U k.val)]

theorem prod_subtype_castSucc_le (n : ℕ) (g : Fin (n + 1) → ℝ) (j : Fin n) : ∏ a : {a : Fin (n + 1) // j.castSucc ≤ a}, g a.1 = g j.castSucc * ∏ a : {a : Fin (n + 1) // j.succ ≤ a}, g a.1 := by
  rw [← Finset.prod_subtype (p := fun a : Fin (n + 1) => j.castSucc ≤ a) (Finset.univ.filter fun a : Fin (n + 1) => j.castSucc ≤ a) (fun x => by simp) g,
    ← Finset.prod_subtype (p := fun a : Fin (n + 1) => j.succ ≤ a) (Finset.univ.filter fun a : Fin (n + 1) => j.succ ≤ a) (fun x => by simp) g]
  have : (Finset.univ.filter fun a : Fin (n + 1) => j.castSucc ≤ a) = insert j.castSucc (Finset.univ.filter fun a : Fin (n + 1) => j.succ ≤ a) := by
    ext a; simp [Fin.le_def, Fin.ext_iff]; omega
  rw [this, Finset.prod_insert (by simp [Fin.le_def])]

theorem prodL (n : ℕ) (g : Fin (n + 1) → ℝ) : ∏ a : {a : Fin (n + 1) // Fin.last n ≤ a}, g a.1 = g (Fin.last n) := by
  rw [← Finset.prod_subtype (p := fun a : Fin (n + 1) => Fin.last n ≤ a) ({Fin.last n} : Finset (Fin (n + 1))) (fun x => by rw [Finset.mem_singleton]; exact Fin.last_le_iff.symm) g, Finset.prod_singleton]

theorem sum_subtype_lt_succ (n : ℕ) (g : Fin n → ℝ) (j : Fin n) : ∑ k : {k : Fin n // k.val < (j.succ : Fin (n + 1)).val}, g k.1 = ∑ k : {k : Fin n // k ≤ j}, g k.1 := by
  rw [← Finset.sum_subtype (p := fun k : Fin n => k.val < (j.succ : Fin (n + 1)).val) (Finset.univ.filter fun k : Fin n => k ≤ j) (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, Fin.val_succ]; omega) g,
    ← Finset.sum_subtype (p := fun k : Fin n => k ≤ j) (Finset.univ.filter fun k : Fin n => k ≤ j) (fun x => by simp) g]

theorem pw (r : ℝ) (hr : 0 < r) (d : ℕ) (e : ℝ) : (r ^ d) ^ e = (r ^ 2) ^ ((d : ℝ) / 2 * e) := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le]
  congr 1; push_cast; ring

end GeneralLinearForms.Proofs₂.TelescopingExponentProduct₂
