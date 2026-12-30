import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.Steps

open Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.SatoTateGroupIdentification
open GeneralLinearForms.Twisted (UnitaryMatrixGroup₂)

namespace Gen
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (V : unitaryGroup ι ℂ) (a b : ι → ℂ)

def F : Matrix ι ι ℂ := V.1 * diagonal a * V.1ᴴ

theorem F_mul_V : F V a * V.1 = V.1 * diagonal a := by rw [F, mul_assoc, show V.1ᴴ * V.1 = 1 from V.2.1, mul_one]
theorem F_mul : F V a * F V b = F V fun i => a i * b i := by
  rw [F.eq_1 V b, ← mul_assoc, ← mul_assoc, F_mul_V, mul_assoc V.1, diagonal_mul_diagonal, F]
theorem F_star : (F V a)ᴴ = F V fun i => conj (a i) := by simp [F, diagonal_conjTranspose, mul_assoc]; rfl
theorem F_neg : -F V a = F V fun i => -a i := by simp [F, ← diagonal_neg]
theorem F_one : F V (fun _ => 1) = 1 := by rw [F, diagonal_one, mul_one]; exact V.2.2
theorem F_trace : (F V a).trace = ∑ i, a i := by rw [F, trace_mul_cycle, show V.1ᴴ * V.1 = 1 from V.2.1, one_mul, trace_diagonal]
theorem F_det : (F V a).det = ∏ i, a i := by rw [F, det_mul_comm, ← mul_assoc, show V.1ᴴ * V.1 = 1 from V.2.1, one_mul, det_diagonal]
theorem F_exp : NormedSpace.exp (F V a) = F V fun i => Complex.exp (a i) := by
  have := exp_units_conj (Unitary.toUnits V) (diagonal a)
  rw [exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ] at this
  exact this

theorem F_iff (M : Matrix ι ι ℂ) : (F V a)ᵀ * M = M * F V b ↔ ∀ i j, a i = b j ∨ (V.1ᵀ * M * V.1) i j = 0 := by
  have u : IsUnit V.1 := (Unitary.toUnits V).isUnit
  rw [← u.mul_left_inj, ← (u.map (transposeRingEquiv ι ℂ)).unop.mul_right_inj]
  show V.1ᵀ * _ = V.1ᵀ * _ ↔ _
  rw [← mul_assoc, ← mul_assoc, ← transpose_mul, F_mul_V, mul_assoc M, F_mul_V, transpose_mul, diagonal_transpose, mul_assoc, mul_assoc, ← mul_assoc V.1ᵀ,
    ← mul_assoc M, ← mul_assoc V.1ᵀ, ← mul_assoc V.1ᵀ, ← Matrix.ext_iff]
  simp only [diagonal_mul, mul_diagonal, mul_comm _ (b _), mul_eq_mul_right_iff]

theorem exists_F {A : Matrix ι ι ℂ} (h : Aᴴ * A = 1) : ∃ V x, A = F V x ∧ ∀ i, ‖x i‖ = 1 := by
  obtain ⟨V, x, e⟩ := LanglandsGroupTheory.Forms.exists_diagonal (mem_unitaryGroup_iff'.2 h)
  refine ⟨V, x, e, fun i => ?_⟩
  have k : F V (fun i => conj (x i) * x i) * V.1 = V.1 * 1 := by rw [← F_mul, ← F_star, ← show A = F V x from e, h, one_mul, mul_one]
  rw [F_mul_V, (show IsUnit V.1 from (Unitary.toUnits V).isUnit).mul_right_inj] at k
  have k := congr($k i i)
  simp only [diagonal_apply_eq, one_apply_eq, Complex.conj_mul'] at k
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast k)

theorem exists_J {A C : Matrix ι ι ℂ} (h : Aᴴ * A = 1) (k : Aᵀ * C = C * -A) : ∃ J : Matrix ι ι ℂ, Jᴴ = -J ∧ J * J = -1 ∧ Jᵀ * C = C * -J := by
  obtain ⟨V, x, rfl, n⟩ := exists_F h
  refine ⟨F V fun i => if 0 < (x i).re ∨ (x i).re = 0 ∧ 0 < (x i).im then .I else -.I, ?_, ?_, ?_⟩
  · rw [F_star, F_neg]; congr 1; ext i; split_ifs <;> simp
  · rw [F_mul, ← F_one V, F_neg]; congr 1; ext i; split_ifs <;> simp
  rw [F_neg, F_iff] at k ⊢
  refine fun i j => (k i j).imp_left fun e => ?_
  have : ¬((x j).re = 0 ∧ (x j).im = 0) := fun z => by simpa [show x j = 0 from Complex.ext z.1 z.2] using n j
  simp only [e, Complex.neg_re, Complex.neg_im]
  split_ifs <;> first | rfl | exact (neg_neg _).symm | (exfalso; grind)

theorem exists_T {ε : ℂ} (h : ε = -1 ∨ ε = 1 ∧ Even (Fintype.card ι)) : ∃ T : Matrix ι ι ℂ, Tᴴ * T = 1 ∧ Tᵀ = -ε • T := by
  rcases h with rfl | ⟨rfl, k, h⟩
  · exact ⟨1, by simp, by simp⟩
  have e : ι ≃ Fin k ⊕ Fin k := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨(J (Fin k) ℂ).submatrix e e, ?_, by simp [J_transpose, submatrix_neg]⟩
  rw [conjTranspose_submatrix, submatrix_mul_equiv, show (J (Fin k) ℂ)ᴴ * J (Fin k) ℂ = 1 by simp [J, fromBlocks_conjTranspose, fromBlocks_multiply], submatrix_one_equiv]

theorem exists_root {d : ℕ} (B : UnitaryMatrixGroup₂ d) {ε : ℂ} (s : B.1ᵀ = ε • B.1) (h : ε = -1 ∨ ε = 1 ∧ Even (Fintype.card ι)) (W : Matrix (Fin d) ι ℂ) (w : Wᴴ * W = 1)
    (q : (W * Wᴴ)ᵀ * B.1 = B.1 * (W * Wᴴ)) : ∃ t : UnitaryMatrixGroup₂ d, t.1ᵀ * B.1 * t.1 = B.1 ∧ t.1 * t.1 = 1 - W * Wᴴ - W * Wᴴ := by
  obtain ⟨T, u, a⟩ := exists_T h
  have w' {κ : Type} (X : Matrix ι κ ℂ) : Wᴴ * (W * X) = X := by rw [← Matrix.mul_assoc, w, Matrix.one_mul]
  obtain ⟨C, c⟩ : ∃ C, C = Wᵀ * B.1 * W := ⟨_, rfl⟩
  have l : Wᴴᵀ * C = B.1 * W := by rw [c, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, q]; simp [Matrix.mul_assoc, w]
  have r : Wᵀ * B.1 = C * Wᴴ := by rw [c, Matrix.mul_assoc, Matrix.mul_assoc, ← q, ← Matrix.mul_assoc, ← transpose_mul]; simp [Matrix.mul_assoc, w]
  have cu : Cᴴ * C = 1 := by
    nth_rw 1 [c]
    rw [conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, show Wᵀᴴ = Wᴴᵀ from rfl, l, ← Matrix.mul_assoc B.1ᴴ, show B.1ᴴ * B.1 = 1 from B.2.1, Matrix.one_mul, w]
  have cu' := mul_eq_one_comm.1 cu
  have cs : Cᵀ = ε • C := by simp [c, s, Matrix.mul_assoc]
  obtain ⟨J, j, jj, jc⟩ := exists_J (A := Cᴴ * T) (C := C) (by rw [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc, ← mul_assoc C, cu', one_mul, u]) (by
    rw [transpose_mul, show Cᴴᵀ = Cᵀᴴ from rfl, cs, a, mul_neg, ← mul_assoc, cu']
    rcases h with rfl | ⟨rfl, -⟩ <;> simp [mul_assoc, cu])
  have jj' : J * (J * Wᴴ) = -Wᴴ := by rw [← Matrix.mul_assoc, jj]; simp
  have t : (1 - W * Wᴴ + W * J * Wᴴ)ᴴ = 1 - W * Wᴴ - W * J * Wᴴ := by simp [j, Matrix.mul_assoc, sub_eq_add_neg]
  have tu : (1 - W * Wᴴ - W * J * Wᴴ) * (1 - W * Wᴴ + W * J * Wᴴ) = 1 := by simp [mul_add, sub_mul, mul_sub, Matrix.mul_assoc, w', jj']
  refine ⟨⟨1 - W * Wᴴ + W * J * Wᴴ, mem_unitaryGroup_iff'.2 (by rw [star_eq_conjTranspose, t, tu])⟩, ?_, ?_⟩
  · have : (W * J * Wᴴ)ᵀ * B.1 = -(B.1 * (W * J * Wᴴ)) := by
      rw [transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, r, ← Matrix.mul_assoc Jᵀ, jc, Matrix.mul_assoc, ← Matrix.mul_assoc, l]
      simp [Matrix.mul_assoc]
    simp only [transpose_add, transpose_sub, transpose_one, add_mul _ _ B.1, sub_mul _ _ B.1, this, q]
    rw [one_mul, ← sub_eq_add_neg, ← mul_one_sub, ← mul_sub, mul_assoc, tu, mul_one]
  · simp [mul_add, add_mul, sub_mul, mul_sub, Matrix.mul_assoc, w', jj', ← sub_eq_add_neg]
end

theorem conj_log {z : ℂ} (h : ‖z‖ = 1) : conj z.log = -z.log := by simp [Complex.log, h]

variable {d : ℕ} {W : Submodule ℂ (ComplexSquareMatrix₆ d)} {P : Subgroup (UnitaryMatrixGroup₂ d)}

theorem full (h : Exps ⊤ P) : Full P := fun s D => by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim 1 s ▸ P.one_mem
  obtain ⟨V, x, e, n⟩ := exists_F (A := s.1) s.2.1
  have l i : Complex.exp (x i).log = x i := Complex.exp_log (by simpa using fun z : x i = 0 => by simpa [z] using n i)
  obtain ⟨u, m, k⟩ := h (F V fun i => (x i).log - if i = ⟨0, hd⟩ then ∑ j, (x j).log else 0) trivial
    (by rw [F_star, F_neg]; congr 1; ext i; split_ifs <;> simp [conj_log (n _)]; ring) (by simp [F_trace])
  refine (Subtype.ext ?_ : u = s) ▸ m
  rw [e, F_det] at D
  rw [k, e, F_exp]; congr 1; ext i
  split_ifs <;> simp [Complex.exp_sub, Complex.exp_sum, l, D]

theorem split (h : Exps W P) {B s : UnitaryMatrixGroup₂ d} (o : Over W B) (k : s.1ᵀ * B.1 * s.1 = B.1) : ∃ V x, s.1 = F V x ∧ (∀ i j, x i = (x j)⁻¹ ∨ (V.1ᵀ * B.1 * V.1) i j = 0) ∧
    ∃ u ∈ P, u.1.det = 1 ∧ u.1 = F V fun i => if x i = -1 then 1 else x i := by
  obtain ⟨V, x, e, n⟩ := exists_F (A := s.1) s.2.1
  have k : s.1ᵀ * B.1 = B.1 * s.1ᴴ := by nth_rw 2 [← k]; rw [mul_assoc, show s.1 * s.1ᴴ = 1 from s.2.2, mul_one]
  rw [e, F_star, F_iff] at k
  simp only [← Complex.inv_eq_conj (n _)] at k
  have l i : Complex.exp (x i).log = x i := Complex.exp_log (by simpa using fun z : x i = 0 => by simpa [z] using n i)
  obtain ⟨f, hf⟩ : ∃ f : Fin d → ℂ, f = fun i => if x i = -1 then 0 else (x i).log := ⟨_, rfl⟩
  have g : (F V f)ᵀ * B.1 = B.1 * -F V f := by
    rw [F_neg, F_iff]
    refine fun i j => (k i j).imp_left fun e => ?_
    simp only [hf, e, inv_eq_iff_eq_inv, inv_neg_one]
    split_ifs with c
    · simp
    · exact Complex.log_inv _ fun a => c (by simpa [n, a] using (Complex.norm_mul_exp_arg_mul_I (x j)).symm)
  have t : (F V f).trace = 0 := by
    have := congr(trace ($g * B.1ᴴ))
    rw [mul_assoc, show B.1 * B.1ᴴ = 1 from B.2.2, mul_one, trace_mul_cycle, show B.1ᴴ * B.1 = 1 from B.2.1, one_mul, trace_transpose, trace_neg] at this
    linear_combination this / 2
  obtain ⟨u, m, v⟩ := h (F V f) (o _ (by rw [g]; simp)) (by rw [F_star, F_neg, hf]; congr 1; ext i; dsimp only; split_ifs <;> simp [*, conj_log (n _)]) t
  rw [F_exp] at v
  refine ⟨V, x, e, k, u, m, by rw [v, F_det, ← Complex.exp_sum, ← F_trace V, t, Complex.exp_zero], ?_⟩
  rw [v, hf]; congr 1; ext i; dsimp only; split_ifs <;> simp [*]

theorem sq_mem (h : Exps W P) {B s : UnitaryMatrixGroup₂ d} (o : Over W B) (k : s.1ᵀ * B.1 * s.1 = B.1) : s * s ∈ P := by
  obtain ⟨V, x, e, -, u, m, -, v⟩ := split h o k
  refine (Subtype.ext ?_ : u * u = s * s) ▸ P.mul_mem m m
  show u.1 * u.1 = s.1 * s.1
  rw [e, v, F_mul, F_mul]; congr 1; ext i; split_ifs <;> simp [*]
end Gen

open Gen in
theorem s_gen : St_gen := fun d W P h => ⟨fun e => full (e ▸ h), fun B ε hε sy o s k D => by
  obtain ⟨V, x, e, c, u, m, du, v⟩ := split h o k
  let Y := V.1.submatrix id (Subtype.val : {i // x i = -1} → _)
  have y : Yᴴ * Y = 1 := by
    rw [← submatrix_one _ Subtype.val_injective, ← show V.1ᴴ * V.1 = 1 from V.2.1]; rfl
  have q : Y * Yᴴ = F V fun i => if x i = -1 then 1 else 0 := by
    ext i j
    rw [F, mul_apply, mul_apply]
    simp only [mul_diagonal, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, ← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) fun a => V.1 i a * V.1ᴴ a j).symm
  have r : s.1 = u.1 * F V fun i => if x i = -1 then -1 else 1 := by rw [e, v, F_mul]; congr 1; ext i; split_ifs <;> simp [*]
  obtain ⟨t, ht, tt⟩ := exists_root B sy (hε.symm.imp_right fun z => ⟨z, by
    have := D z
    rw [r, det_mul, du, one_mul, F_det, ← Finset.prod_filter, Finset.prod_const, neg_one_pow_eq_one_iff_even (by norm_num)] at this
    rwa [Fintype.card_subtype]⟩) Y y (by
      rw [q, F_iff]
      exact fun i j => (c i j).imp_left fun e => by simp only [e, inv_eq_iff_eq_inv, inv_neg_one])
  refine (Subtype.ext ?_ : u * (t * t) = s) ▸ P.mul_mem m (sq_mem h o ht)
  show u.1 * (t.1 * t.1) = s.1
  rw [r, tt, q, ← F_one V]
  simp only [F, ← mul_sub, ← sub_mul, diagonal_sub]
  congr; ext i; split_ifs <;> simp⟩

end GeneralLinearForms.Link.SatoTateGroupIdentification
