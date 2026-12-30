import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Polynomial

private theorem sl_co {R : Type} [CommRing R] (r : R[X]) (a : R) (i : ℕ) (h : r.natDegree ≤ i + 1) :
    (taylor a r - r).coeff i = (i + 1 : ℕ) * r.coeff (i + 1) * a := by
  have h1 : (hasseDeriv i r).natDegree ≤ 1 := (natDegree_hasseDeriv_le r i).trans (by omega)
  rw [coeff_sub, taylor_coeff, eq_X_add_C_of_natDegree_le_one h1, hasseDeriv_coeff, hasseDeriv_coeff]
  simp [add_comm 1 i]

theorem SL_of : SL := by
  intro P R _ _ N Φ l hΦ hl
  have key : ∀ (n : ℕ) (l : List P), (∀ x ∈ l, x ∈ N) → ∀ m, l.length + m = n → ∃ r : R[X], r.natDegree ≤ m ∧
      r.coeff m * m.factorial = n.factorial * (l.map Φ).prod ∧ ∀ x ∈ N, IteratedDifference₃ l (Φ ^ n) x = r.eval (Φ x) := by
    intro n l
    induction l with
    | nil =>
      intro _ m h
      obtain rfl : m = n := by simpa using h
      exact ⟨X ^ m, natDegree_X_pow_le m, by simp, fun x _ => by simp [IteratedDifference₃]⟩
    | cons k l ih =>
      intro hl m h
      obtain ⟨r, h1, h2, h3⟩ := ih (fun a ha => hl a (by simp [ha])) (m + 1) (by simp at h; omega)
      have hk : k ∈ N := hl k (by simp)
      refine ⟨taylor (Φ k) r - r, ?_, ?_, fun x hx => ?_⟩
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro i hi
        rw [sl_co r _ i (by omega), coeff_eq_zero_of_natDegree_lt (show r.natDegree < i + 1 by omega)]
        simp
      · rw [sl_co r _ m h1, List.map_cons, List.prod_cons]
        rw [Nat.factorial_succ, Nat.cast_mul] at h2
        linear_combination Φ k * h2
      · change IteratedDifference₃ l _ (x * k) - IteratedDifference₃ l _ x = _
        rw [h3 _ (mul_mem hx hk), h3 _ hx, eval_sub, taylor_eval, hΦ x hx k hk]
  intro x hx
  obtain ⟨r, h1, h2, h3⟩ := key l.length l hl 0 rfl
  rw [h3 x hx, eq_C_of_natDegree_le_zero h1, eval_C, ← h2]
  simp
end ProPGrothendieck.CuspidalExtension
