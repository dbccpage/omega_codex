import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.DistinctRatios

open Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.SatoTateGroupIdentification
open GeneralLinearForms.Twisted (UnitaryMatrixGroup₂)
open Ratio

namespace Three
variable {W : Submodule ℂ (ComplexSquareMatrix₆ 3)}

def Goal (W : Submodule ℂ (ComplexSquareMatrix₆ 3)) : Prop := W = ⊤ ∨ ∃ B : UnitaryMatrixGroup₂ 3, B.1ᵀ = B.1 ∧ Over W B ∧ ∀ s, Keeps W s → ∃ c : ℂ, s.1ᵀ * B.1 * s.1 = c • B.1

theorem tr_mul (V : UnitaryMatrixGroup₂ 3) (X : ComplexSquareMatrix₆ 3) : V.1ᵀ * ((star V.1)ᵀ * X) = X := by rw [← mul_assoc, ← transpose_mul, V.2.1, transpose_one, one_mul]
theorem tr_mul' (V : UnitaryMatrixGroup₂ 3) (X : ComplexSquareMatrix₆ 3) : (star V.1)ᵀ * (V.1ᵀ * X) = X := by rw [← mul_assoc, ← transpose_mul, V.2.2, transpose_one, one_mul]

theorem of_unitaryConj (V : UnitaryMatrixGroup₂ 3) (h : Goal (cj V W)) : Goal W := by
  refine h.imp (eq_top_of_cj_eq_top V) fun ⟨B, s, o, k⟩ => ⟨⟨(star V.1)ᵀ * B.1 * star V.1, mul_mem (mul_mem (transpose_mem_unitaryGroup_iff.2 (star V).2) B.2) (star V).2⟩, ?_,
    fun X e => (mem_cj' V).1 (o _ ?_), fun u ku => (k _ (keeps_unitaryConj V ku)).imp fun c e => ?_⟩
  · simp only [transpose_mul, transpose_transpose, s, mul_assoc]
  · simpa only [transpose_mul, mul_add, add_mul, mul_assoc, tr_mul, V.2.1, mul_one, mul_zero, zero_mul] using congr(V.1ᵀ * $e * V.1)
  · simpa only [Submonoid.coe_mul, Unitary.coe_star, transpose_mul, mul_assoc, tr_mul', V.2.2, mul_one, Matrix.mul_smul, Matrix.smul_mul] using congr((star V.1)ᵀ * $e * star V.1)

theorem gaps (h : Prim W) {x : Fin 3 → ℝ} (m : diagonal (fun i => (x i : ℂ)) ∈ W) (a : x 0 < x 1) (b : x 1 < x 2) (c : x 0 + x 2 ≠ 2 * x 1) : W = ⊤ := by
  refine top_of_diag h m fun i j k l => ?_
  norm_cast
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp <;> grind

def form (c : ℂ) : ComplexSquareMatrix₆ 3 := !![0, 0, 1; 0, -c, 0; 1, 0, 0]
theorem lie_iff {b c : ℂ} (e : b * c = 1) {X : ComplexSquareMatrix₆ 3} : Xᵀ * form c + form c * X = 0 ↔ X 0 2 = 0 ∧ X 2 0 = 0 ∧ X 1 1 = 0 ∧ X 2 2 = -X 0 0 ∧ X 1 2 = X 0 1 * b ∧ X 2 1 = X 1 0 * c := by
  simp only [← Matrix.ext_iff, Matrix.add_apply, mul_apply, Fin.sum_univ_three]
  simp [form, Fin.forall_fin_succ]
  grind
theorem eq_smul {b c : ℂ} (e : b * c = 1) {C : ComplexSquareMatrix₆ 3} (q : (diagonal ![1, 0, -1])ᵀ * C + C * diagonal ![1, 0, -1] = 0)
    (r : !![0, 1, 0; 0, 0, b; 0, 0, 0]ᵀ * C + C * !![0, 1, 0; 0, 0, b; 0, 0, 0] = 0) : C = C 0 2 • form c := by
  simp only [← Matrix.ext_iff, Matrix.add_apply, mul_apply, Fin.sum_univ_three] at *
  simp [form, Fin.forall_fin_succ] at *
  grind
theorem of_keeps {s : UnitaryMatrixGroup₂ 3} {X B : ComplexSquareMatrix₆ 3} (e : (s.1 * X * star s.1)ᵀ * B + B * (s.1 * X * star s.1) = 0) : Xᵀ * (s.1ᵀ * B * s.1) + s.1ᵀ * B * s.1 * X = 0 := by
  simpa only [transpose_mul, mul_add, add_mul, mul_assoc, tr_mul, s.2.1, mul_one, mul_zero, zero_mul] using congr(s.1ᵀ * $e * s.1)

theorem of_H (h : Prim W) (m : diagonal ![1, 0, -1] ∈ W) : Goal W := by
  refine or_iff_not_imp_left.2 fun nt => ?_
  have p {Y} (y : Y ∈ W) := part (ad_diag h.1 m) y
  have dg {X} (x : X ∈ W) : X 0 0 + X 2 2 = 2 * X 1 1 := by
    by_contra n
    obtain ⟨g, e⟩ : ∃ g, g * (X 0 0 + X 2 2 - 2 * X 1 1) = 1 := ⟨_, inv_mul_cancel₀ (sub_ne_zero.2 n)⟩
    refine nt (gaps h (x := ![0, 1, 3]) ?_ (by simp) (by simp) (by simp))
    convert W.add_mem (W.add_mem (W.smul_mem (1 - g * X 1 1) h.1.1) (W.smul_mem (g * X 1 1 - 1 - g * X 0 0) m)) (W.smul_mem g (p x 0)) using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> grind
  have up {Y} (y : Y ∈ W) : !![0, Y 0 1, 0; 0, 0, Y 1 2; 0, 0, 0] ∈ W := by
    convert p y 1 using 1; ext i j; fin_cases i <;> fin_cases j <;> simp <;> grind
  have pol {X Y} (x : X ∈ W) (y : Y ∈ W) : X 0 1 * conj (Y 0 1) = X 1 2 * conj (Y 1 2) := by
    have := dg ((h.1.2 _ x).2 _ (h.1.2 _ (up y)).1)
    simp [mul_apply, Fin.sum_univ_three] at this
    linear_combination this / 3
  obtain ⟨Y, y, ne⟩ : ∃ Y ∈ W, Y 0 1 ≠ 0 := by
    by_contra! z
    refine absurd (moves h (S := {1}) (fun Y y hy l hl k hk => ?_) rfl 0) (by simp)
    have : Y 1 2 = 0 := by simpa [z Y y] using pol y y
    subst hk; fin_cases l
    · exact z Y y
    · exact absurd rfl hl
    · simpa [this] using (hy.apply 2 1).symm
  obtain ⟨b, hE⟩ : ∃ b, !![0, 1, 0; 0, 0, b; 0, 0, 0] ∈ W := ⟨_, by simpa [ne] using up (W.smul_mem (Y 0 1)⁻¹ y)⟩
  have bb : b * conj b = 1 := by simpa using (pol hE hE).symm
  have u1 {X} (x : X ∈ W) : X 0 1 = X 1 2 * conj b := by simpa using pol x hE
  have u2 {X} (x : X ∈ W) : X 0 2 = 0 := by
    have := u1 ((h.1.2 _ x).2 _ (h.1.2 _ hE).1)
    simp [mul_apply, Fin.sum_univ_three] at this
    linear_combination b * this / 2 - X 0 2 * bb
  have lie {X} (x : X ∈ W) (t : X.trace = 0) : Xᵀ * form (conj b) + form (conj b) * X = 0 := by
    have l1 : X 1 0 = X 2 1 * b := by simpa using congr(conj $(u1 (h.1.2 _ x).1))
    rw [trace_fin_three] at t
    exact (lie_iff bb).2 ⟨u2 x, by simpa using u2 (h.1.2 _ x).1, by linear_combination (t - dg x) / 3, by linear_combination (2 * t + dg x) / 3,
      by linear_combination -b * u1 x - X 1 2 * bb, by linear_combination -conj b * l1 - X 2 1 * bb⟩
  refine ⟨⟨form (conj b), mem_unitaryGroup_iff.2 ?_⟩, ?_, fun X e => ?_, fun s k => ⟨_, eq_smul bb (of_keeps (lie (k _ m) ?_)) (of_keeps (lie (k _ hE) ?_))⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [form, mul_apply, Fin.sum_univ_three, mul_comm, bb]
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · convert W.add_mem (W.add_mem (W.smul_mem (X 0 0) m) (W.smul_mem (X 0 1) hE)) (W.smul_mem (X 1 0) (h.1.2 _ hE).1) using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [(lie_iff bb).1 e]
  all_goals rw [trace_mul_comm, star_mul_mul]; simp [Fin.sum_univ_three]

theorem of_ap (h : Prim W) {x : Fin 3 → ℝ} (m : diagonal (fun i => (x i : ℂ)) ∈ W) (a : x 0 ≠ x 1) (c : x 0 + x 2 = 2 * x 1) : Goal W := by
  have a' : (x 0 - x 1 : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 a
  have c' : (x 0 + x 2 : ℂ) = 2 * x 1 := by exact_mod_cast c
  refine of_H h ((W.smul_mem_iff a').1 ?_)
  convert W.sub_mem m (W.smul_mem (x 1 : ℂ) h.1.1) using 1
  ext i j; fin_cases i <;> fin_cases j <;> simp
  linear_combination -c'

theorem of_det (h : Prim W) {Z : ComplexSquareMatrix₆ 3} (z : Z ∈ W) (hZ : Z.IsHermitian) (n : Z ≠ 0) (t : Z.trace = 0) (e : Z.det = 0) : Goal W := by
  obtain ⟨V, x, m, rfl⟩ := exists_sorted hZ
  rw [trace_mul_comm, star_mul_mul, trace_diagonal, Fin.sum_univ_three] at t
  rw [det_mul_comm, star_mul_mul, det_diagonal, Fin.prod_univ_three] at e
  norm_cast at t e
  have a : x 0 ≤ x 1 := m (by simp)
  have b : x 1 ≤ x 2 := m (by simp)
  have c : x 1 = 0 := by rcases mul_eq_zero.1 e with e | e; rcases mul_eq_zero.1 e with e | e; all_goals linarith
  refine of_unitaryConj V (of_ap (prim_unitaryConj V h) z (fun r => n ?_) (by linarith))
  have (i : Fin 3) : x i = 0 := by fin_cases i <;> simp <;> linarith
  simp [this]

theorem of_eq (h : Prim W) {x : Fin 3 → ℝ} (m : diagonal (fun i => (x i : ℂ)) ∈ W) (a : x 0 ≠ x 2) (c : x 1 = x 0 ∨ x 1 = x 2) : Goal W := by
  by_contra n
  refine a (moves h (S := {i | x i = x 2}) (fun Y y hy l hl k hk => by_contra fun ne => n ?_) rfl 0)
  refine of_det h (ad_diag h.1 m _ (ad_diag h.1 m _ y)) (.ext fun i j => ?_) (fun z => ?_) (by simp [trace]) ?_
  · simp [← hy.apply i j]; ring
  · have : x l ≠ x k := fun r => hl (r.trans hk)
    simpa [ne, sub_eq_zero, this] using congrFun₂ z l k
  · rcases c with c | c <;> simp [det_fin_three, c]
end Three
open _root_.GeneralLinearForms.Link.SatoTateGroupIdentification.Three

theorem s_three : St_three := fun W h => by
  obtain ⟨V, x, m, z, i, n⟩ := exists_diag h (a := 0) (b := 1) (by simp)
  have h' := prim_unitaryConj V h
  have a : x 0 ≤ x 1 := m (by simp)
  have b : x 1 ≤ x 2 := m (by simp)
  refine of_unitaryConj V ?_
  by_cases c : x 1 = x 0 ∨ x 1 = x 2
  · exact of_eq h' z (fun r => n (le_antisymm (r ▸ m (Fin.le_last i)) (m (Fin.zero_le i)))) c
  · by_cases e : x 0 + x 2 = 2 * x 1
    · exact of_ap h' z (by grind) e
    · exact .inl (gaps h' z (by grind) (by grind) e)

end GeneralLinearForms.Link.SatoTateGroupIdentification
