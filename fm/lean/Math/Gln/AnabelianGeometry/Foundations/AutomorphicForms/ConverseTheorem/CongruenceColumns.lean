import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.GoodLocalData
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.TwistedCuspForm
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.Approximation₂
open ConverseTheoremMatrixIdentities WhittakerUnfolding GoodLocalData B2
section
variable {K : Type} [Field K] {k : ℕ} (O : ValuationSubring K) {I : Type} [Fintype I]
theorem den (x : I → K) : ∃ b : K, b ≠ 0 ∧ ∀ i, x i * b ∈ O := by
  by_cases h : x = 0
  · exact ⟨1, one_ne_zero, by simp [h]⟩
  obtain ⟨j, a, b⟩ := max_ent O x h
  exact ⟨(x j)⁻¹, inv_ne_zero a, fun i => div_eq_mul_inv (x i) _ ▸ b i⟩
theorem two (l l' : I → K) (h : ∀ i, l i ∈ O) (h' : ∀ i, l' i ∈ O) {i j} (a : l i = 1) (b : l' j = 1) :
    ∃ w : I → K, (∀ i, w i ∈ O) ∧ O.valuation (l ⬝ᵥ w) = 1 ∧ O.valuation (l' ⬝ᵥ w) = 1 := by
  have s : ∀ i j : I, (Pi.single i 1 : I → K) j ∈ O := fun i j => by rw [Pi.single_apply]; exact ite_mem _
  rcases ((O.valuation_le_one_iff _).2 (h' i)).eq_or_lt with c | c
  · exact ⟨_, s i, by simp [a], by simp [c]⟩
  rcases ((O.valuation_le_one_iff _).2 (h j)).eq_or_lt with d | d
  · exact ⟨_, s j, by simp [d], by simp [b]⟩
  exact ⟨Pi.single i 1 + Pi.single j 1, fun c => add_mem (s _ _) (s _ _), by simpa [a] using O.valuation.map_one_add_of_lt d,
    by simpa [b, add_comm] using O.valuation.map_one_add_of_lt c⟩
theorem stab {l w w' : I → K} {c : K} (h : ∀ i, l i / c ∈ O) (hw : ∀ i, w i ∈ O) (e : O.valuation ((fun i => l i / c) ⬝ᵥ w) = 1)
    (d : ∀ i, O.valuation (w' i - w i) < 1) (i j) : l i * w' j / (l ⬝ᵥ w') ∈ O := by
  have c0 : c ≠ 0 := by rintro rfl; simp [dotProduct] at e
  have e1 : O.valuation ((fun i => l i / c) ⬝ᵥ (w' - w)) < 1 := O.valuation.map_sum_lt one_ne_zero fun i _ => by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h i))).trans_lt (d i)
  have e2 := O.valuation.map_add_eq_of_lt_left (e ▸ e1)
  rw [← dotProduct_add, add_sub_cancel, e] at e2
  have e3 : l ⬝ᵥ w' = c * ((fun i => l i / c) ⬝ᵥ w') := by
    simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by field_simp
  have : w' j ∈ O := by simpa using add_mem ((O.valuation_le_one_iff _).1 (d j).le) (hw j)
  rw [e3, ← div_mul_div_comm]
  exact mul_mem (h i) (by rwa [← O.valuation_le_one_iff, map_div₀, e2, div_one, O.valuation_le_one_iff])
theorem rows (l l' : I → K) (h : l ≠ 0) (h' : l' ≠ 0) : ∃ w : I → K, ∀ w' : I → K, (∀ i, O.valuation (w' i - w i) < 1) → ∀ i j,
    l i * w' j / (l ⬝ᵥ w') ∈ O ∧ l' i * w' j / (l' ⬝ᵥ w') ∈ O := by
  obtain ⟨i, a, b⟩ := max_ent O l h
  obtain ⟨j, a', b'⟩ := max_ent O l' h'
  obtain ⟨w, c, d, e⟩ := two O _ _ b b' (div_self a) (div_self a')
  exact ⟨w, fun w' h i j => ⟨stab O b c d h i j, stab O b' c e h i j⟩⟩
def uu (s : Fin (k + 2) → K) : Fin (k + 1) → K := fun i => -(s i.castSucc / s (Fin.last _))
theorem mul_inv_col_uu_apply_last {s : Fin (k + 2) → K} (h : s (Fin.last _) ≠ 0) (p : GL (Fin (k + 2)) K) (j) : (p * (col (uu s))⁻¹).val j (Fin.last _) = (p.val *ᵥ s) j / s (Fin.last _) := by
  simp [col_neg, col_val, ex, uu, mul_apply, mulVec, dotProduct, Fin.sum_univ_castSucc (n := k + 1), add_div, Finset.sum_div, mul_div_assoc, h]
theorem col_uu_mulVec_castSucc_eq_zero {s : Fin (k + 2) → K} (h : s (Fin.last _) ≠ 0) (a : Fin (k + 1)) : ((col (uu s)).val *ᵥ s) a.castSucc = 0 := by
  simp [col_val, ex, uu, mulVec, dotProduct, Fin.sum_univ_castSucc (n := k + 1), one_apply, h]
theorem col_row (u : Fin (k + 1) → K) (p : GL (Fin (k + 2)) K) (j) : (col u * p).val (Fin.last _) j = p.val (Fin.last _) j := by
  simp [col_val, ex, mul_apply, Fin.sum_univ_castSucc (n := k + 1)]
theorem basis (l : Fin k) (γ : GL (Fin k) K) : ∃ β : GL (Fin k) K, ∀ a, a = 1 ∨ a = γ → ∃ (c : K) (j : _), ∀ s, (β.val *ᵥ s) j = c * (a.val *ᵥ s) l := by
  by_cases h : ∃ j ≠ l, γ.val l j ≠ 0
  · obtain ⟨j, a, b⟩ := h
    refine ⟨ur j _ b, ?_⟩
    rintro _ (rfl | rfl)
    · exact ⟨1, l, fun s => by simp [ur, mulVec, a.symm]⟩
    · exact ⟨1, j, fun s => by simp [ur, mulVec]⟩
  push Not at h
  have : γ.val l l ≠ 0 := fun e => row_ne γ l (funext fun j => by by_cases a : j = l; exacts [a ▸ e, h j a])
  refine ⟨1, ?_⟩
  rintro _ (rfl | rfl)
  · exact ⟨1, l, by simp⟩
  · refine ⟨_, l, fun s => (eq_inv_mul_iff_mul_eq₀ this).2 ?_⟩
    rw [Units.val_one, one_mulVec]
    rw [mulVec, dotProduct, Finset.sum_eq_single l (fun j _ a => by simp [h j a]) (by simp)]
end
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {V : P ka K} {N : ℤ}
theorem cong_aux {h h' : GL (Fin k) K} (a : Cong V N h) (b : h' ∈ Kx k V) (t) (ht : B.IsUnif V t) (i j) : V.1.valuation (((h.val - 1) * h'.val) i j) ≤ V.1.valuation t ^ N := by
  rw [mul_apply]
  refine V.1.valuation.map_sum_le fun c _ => ?_
  rw [map_mul]; exact (mul_le_of_le_one_right' (valuation_entry_le_one_of_mem_Kx b _ _)).trans (a.2 t ht _ _)
theorem cong_mul {h h' : GL (Fin k) K} (a : Cong V N h) (b : Cong V N h') : Cong V N (h * h') := ⟨mul_mem a.1 b.1, fun t ht i j => by
  rw [show (h * h').val - 1 = (h.val - 1) * h'.val + (h'.val - 1) by rw [Units.val_mul]; noncomm_ring]
  exact V.1.valuation.map_add_le (cong_aux a b.1 t ht i j) (b.2 t ht i j)⟩
theorem cong_inv {h : GL (Fin k) K} (a : Cong V N h) : Cong V N h⁻¹ := ⟨inv_mem a.1, fun t ht i j => by
  rw [show h⁻¹.val - 1 = -((h.val - 1) * h⁻¹.val) by rw [sub_mul, Units.mul_inv, one_mul, neg_sub], neg_apply, Valuation.map_neg]
  exact cong_aux a (inv_mem a.1) t ht i j⟩
variable (V N) in
def IsCongruentLastBasisVector (s : Fin (k + 2) → K) : Prop := ∀ t, B.IsUnif V t → ∀ i, V.1.valuation (s i - (Pi.single (Fin.last _) 1 : Fin (k + 2) → K) i) ≤ V.1.valuation t ^ N
theorem IsCongruentLastBasisVector.mul {s : Fin (k + 2) → K} (h : IsCongruentLastBasisVector V N s) {γ : GL (Fin (k + 2)) K} (a : Cong V N γ) : IsCongruentLastBasisVector V N (γ.val *ᵥ s) := fun t ht i => by
  have : (γ.val *ᵥ s) i - (Pi.single (Fin.last _) 1 : Fin (k + 2) → K) i = (γ.val *ᵥ (s - Pi.single (Fin.last _) 1)) i + (γ.val - 1) i (Fin.last _) := by
    simp [mulVec_sub, one_apply, Pi.single_apply]
  rw [this, mulVec, dotProduct]
  refine V.1.valuation.map_add_le (V.1.valuation.map_sum_le fun c _ => ?_) (a.2 t ht _ _)
  rw [map_mul]; exact (mul_le_of_le_one_left' (valuation_entry_le_one_of_mem_Kx a.1 _ _)).trans (h t ht _)
theorem IsCongruentLastBasisVector.col {s : Fin (k + 2) → K} (h : IsCongruentLastBasisVector V N s) (hN : 0 < N) {π : Kˣ} (hp : B.IsUnif V (π : K)) : s (Fin.last _) ≠ 0 ∧ Cong V N (col (uu s)) := by
  have p1 := zpow_lt_one₀ (by simp [zero_lt_iff]) hp.1 hN
  have e : V.1.valuation (s (Fin.last _)) = 1 := by simpa using V.1.valuation.map_one_add_of_lt ((h _ hp (Fin.last _)).trans_lt p1)
  have u : ∀ t, B.IsUnif V t → ∀ i, V.1.valuation (uu s i) ≤ V.1.valuation t ^ N := fun t ht i => by simpa [uu, e] using h t ht i.castSucc
  refine ⟨fun a => by simp [a] at e, col_K matrix_identities_hold fun i => (V.1.valuation_le_one_iff _).1 ((u _ hp i).trans p1.le), fun t ht i j => ?_⟩
  rw [Matrix.sub_apply, WhittakerUnfolding.col_apply matrix_identities_hold, one_apply, add_sub_cancel_left]
  split_ifs
  · induction i using Fin.lastCases <;> simp [u t ht]
  · simp
end PadicSections.G.FunctionFieldLanglands.Cv.Approximation₂
