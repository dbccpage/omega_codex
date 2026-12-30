import Mathlib.LinearAlgebra.Matrix.Swap
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.Convergence

section

open Abc.ThetaFunction
namespace Abc.ThetaBound

open Matrix Complex

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

def inBasis (U : GL ν ℤ) (Y : Matrix ν ν ℝ) : Matrix ν ν ℝ :=
  ((U : Matrix ν ν ℤ).map (↑))ᵀ * Y * (U : Matrix ν ν ℤ).map (↑)

noncomputable def imForm (Ω : Matrix ν ν ℂ) (x : ν → ℝ) : ℝ := x ⬝ᵥ Ω.map im *ᵥ x

noncomputable def imTrace (Ω : Matrix ν ν ℂ) : ℝ := ∑ i, (Ω i i).im

def Above (K : ℕ) (Ω : Matrix ν ν ℂ) : Prop := ∀ x : ν → ℝ, ∑ i, x i ^ 2 ≤ K * imForm Ω x

def IsWeight (p : (ν → ℝ) → ℂ) : Prop := ∀ x, ‖p x‖ ≤ Real.exp (∑ i, |x i|)

noncomputable def gaussian (Ω : Matrix ν ν ℂ) (s x : ν → ℝ) : ℂ :=
  expPiI (complexOfReal x ⬝ᵥ Ω *ᵥ complexOfReal x + 2 * (complexOfReal x ⬝ᵥ complexOfReal s))

noncomputable def cosetSum (N : ℕ) (Ω : Matrix ν ν ℂ) (s v : ν → ℝ) (p : (ν → ℝ) → ℂ) : ℂ :=
  ∑' n : ν → ℤ, p (fun i => v i + N * n i) * gaussian Ω s fun i => v i + N * n i

noncomputable def moment (Ω : Matrix ν ν ℂ) (a : RealVector ν) (p : (ν → ℝ) → ℂ) : ℂ :=
  expPiI (-(complexOfReal a.1 ⬝ᵥ complexOfReal a.2)) * cosetSum 1 Ω a.2 a.1 p

end

variable {g : ℕ}

noncomputable def schurComplement (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) :
    Matrix (Fin g) (Fin g) ℝ :=
  of fun i j => Y i.succ j.succ - Y 0 i.succ * Y 0 j.succ / Y 0 0

structure HermiteReduced (Y : Matrix (Fin g) (Fin g) ℝ) : Prop where
  size : ∀ i j, |Y i j| ≤ g * Y j j
  form : ∀ x : Fin g → ℝ, ∑ i, Y i i * x i ^ 2 ≤ (g + 1).factorial * (x ⬝ᵥ Y *ᵥ x)

structure Reduced (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop where
  symm : Ω.IsSymm
  re_le : ∀ i j, |(Ω i j).re| ≤ 1 / 2
  half_le : ∀ i, 1 / 2 ≤ (Ω i i).im
  hermite : HermiteReduced (Ω.map im)

end Abc.ThetaBound

end

section

open Abc.ThetaFunction
namespace Abc.ThetaBound

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Y : Matrix ν ν ℝ}

theorem inBasis_mul (U W : GL ν ℤ) (Y : Matrix ν ν ℝ) :
    inBasis (U * W) Y = inBasis W (inBasis U Y) := by
  have h : ((U * W : GL ν ℤ) : Matrix ν ν ℤ).map ((↑) : ℤ → ℝ) =
      (U : Matrix ν ν ℤ).map (↑) * (W : Matrix ν ν ℤ).map (↑) := by
    rw [Units.val_mul]
    exact Matrix.map_mul (f := Int.castRingHom ℝ)
  simp only [inBasis, h, transpose_mul, Matrix.mul_assoc]

theorem posDef_inBasis (h : Y.PosDef) (U : GL ν ℤ) : (inBasis U Y).PosDef := by
  have hU : IsUnit ((U : Matrix ν ν ℤ).map ((↑) : ℤ → ℝ)) :=
    U.isUnit.map (Int.castRingHom ℝ).mapMatrix
  simpa [inBasis, conjTranspose_eq_transpose_of_trivial] using
    h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hU)

private theorem inBasis_diagonal (U : GL ν ℤ) (Y : Matrix ν ν ℝ) (i : ν) :
    inBasis U Y i i = (fun a => (U a i : ℝ)) ⬝ᵥ Y *ᵥ fun a => (U a i : ℝ) := by
  rw [inBasis, Matrix.mul_assoc, Matrix.mul_apply]
  simp [dotProduct, mulVec, Matrix.mul_apply]

omit [DecidableEq ν] in
private theorem finite_form_le (h : Y.PosDef) (R : ℝ) :
    {c : ν → ℤ | ((fun a => (c a : ℝ)) ⬝ᵥ Y *ᵥ fun a => (c a : ℝ)) ≤ R}.Finite := by
  obtain ⟨e, he, hY⟩ := exists_mul_sq_sum_abs_le_of_posDef h
  obtain ⟨N, hN⟩ := exists_nat_ge (R / e + 1)
  refine (Set.Finite.pi' fun _ : ν => Set.finite_Icc (-(N : ℤ)) N).subset fun c hc a => ?_
  have h1 : |(c a : ℝ)| ≤ ∑ i, |(c i : ℝ)| :=
    Finset.single_le_sum (f := fun i => |(c i : ℝ)|) (fun i _ => abs_nonneg _) (Finset.mem_univ a)
  have h2 : (∑ i, |(c i : ℝ)|) ^ 2 ≤ R / e := by
    rw [le_div_iff₀' he]
    exact (hY _).trans hc
  have h3 : |(c a : ℝ)| ≤ N := by
    nlinarith [sq_nonneg (∑ i, |(c i : ℝ)| - 1), sq_nonneg (∑ i, |(c i : ℝ)|)]
  exact abs_le.1 (by exact_mod_cast h3)

theorem exists_minimal_basis (h : Y.PosDef) (k : ν) :
    ∃ U : GL ν ℤ, ∀ (W : GL ν ℤ) i, inBasis U Y k k ≤ inBasis W Y i i := by
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : GL ν ℤ, U₀ = 1 := ⟨1, rfl⟩
  set q : (ν → ℤ) → ℝ := fun c => (fun a => (c a : ℝ)) ⬝ᵥ Y *ᵥ fun a => (c a : ℝ) with hq
  have hfin : {c | (∃ W : GL ν ℤ, c = fun a => W a k) ∧ q c ≤ q fun a => U₀ a k}.Finite :=
    (finite_form_le h _).subset fun c hc => hc.2
  obtain ⟨c, ⟨⟨U, rfl⟩, hU⟩, hmin⟩ := Set.exists_min_image _ q hfin ⟨_, ⟨U₀, rfl⟩, le_rfl⟩
  refine ⟨U, fun W i => ?_⟩
  rw [inBasis_diagonal, inBasis_diagonal]
  change q (fun a => U a k) ≤ q fun a => W a i
  by_cases hW : q (fun a => W a i) ≤ q fun a => U₀ a k
  · refine hmin _ ⟨⟨W * GeneralLinearGroup.swap ℤ k i, funext fun a => ?_⟩, hW⟩
    exact (mul_swap_apply_left k i a (W : Matrix ν ν ℤ)).symm
  · exact hU.trans (not_le.1 hW).le

end Abc.ThetaBound

end

namespace Abc.ThetaBound

open Matrix Complex

variable {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}

private theorem form_eq_schurComplement (h : Y.IsSymm) (h0 : Y 0 0 ≠ 0) (x : Fin (g + 1) → ℝ) :
    x ⬝ᵥ Y *ᵥ x = Y 0 0 * (x 0 + ∑ i : Fin g, Y 0 i.succ / Y 0 0 * x i.succ) ^ 2 +
      Fin.tail x ⬝ᵥ schurComplement Y *ᵥ Fin.tail x := by
  have hs : ∀ i : Fin g, Y i.succ 0 = Y 0 i.succ := fun i => h.apply 0 i.succ
  have e : Fin.tail x ⬝ᵥ schurComplement Y *ᵥ Fin.tail x =
      ∑ i : Fin g, x i.succ * ∑ j : Fin g, Y i.succ j.succ * x j.succ -
        (∑ i : Fin g, Y 0 i.succ * x i.succ) ^ 2 / Y 0 0 := by
    rw [sq, Finset.sum_mul_sum]
    simp only [dotProduct, mulVec, schurComplement, of_apply, Fin.tail, Finset.sum_div,
      Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have c : ∑ i : Fin g, Y 0 i.succ / Y 0 0 * x i.succ = (∑ i : Fin g,
    Y 0 i.succ * x i.succ) / Y 0 0 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have d : ∑ i : Fin g, x i.succ * (Y 0 i.succ * x 0) = x 0 * ∑ i : Fin g,
    Y 0 i.succ * x i.succ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, c]
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, hs, mul_add, Finset.sum_add_distrib]
  rw [d]
  field_simp
  ring

theorem posDef_schurComplement (h : Y.PosDef) : (schurComplement Y).PosDef := by
  have hY : Y.IsSymm := by simpa using h.isHermitian
  have h0 : 0 < Y 0 0 := h.diag_pos
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simp only [conjTranspose_apply, star_trivial, schurComplement, of_apply, hY.apply i.succ j.succ]
    ring
  · let y : Fin (g + 1) → ℝ := Fin.cons (-∑ i : Fin g, Y 0 i.succ / Y 0 0 * x i) x
    have hy : y ≠ 0 := fun e => hx (funext fun i => by simpa [y] using congrFun e i.succ)
    have p := h.dotProduct_mulVec_pos hy
    rw [star_trivial, form_eq_schurComplement hY h0.ne'] at p
    simpa [y] using p

theorem HermiteReduced.of_schurComplement (h : Y.IsSymm) (h0 : 0 < Y 0 0) (least : ∀ i,
    Y 0 0 ≤ Y i i)
    (size : ∀ i : Fin g, |Y 0 i.succ| ≤ Y 0 0 / 2) (k : HermiteReduced (schurComplement Y)) :
      HermiteReduced Y := by
  have hz : ∀ i j : Fin g,
    Y i.succ j.succ = schurComplement Y i j + Y 0 i.succ * Y 0 j.succ / Y 0 0 :=
    fun i j => by simp [schurComplement]
  have hq : ∀ i j : Fin g, |Y 0 i.succ * Y 0 j.succ / Y 0 0| ≤ Y 0 0 / 4 := fun i j => by
    rw [abs_div, abs_mul, abs_of_pos h0, div_le_iff₀ h0]
    have := mul_le_mul (size i) (size j) (abs_nonneg _) (by positivity)
    linarith
  have lo : ∀ i : Fin g, 3 * Y i.succ i.succ ≤ 4 * schurComplement Y i i := fun i => by
    have := le_of_abs_le (hq i i)
    have := hz i i
    have := least i.succ
    linarith
  have up : ∀ i : Fin g, schurComplement Y i i ≤ Y i.succ i.succ := fun i => by
    have : 0 ≤ Y 0 i.succ * Y 0 i.succ / Y 0 0 := div_nonneg (mul_self_nonneg _) h0.le
    have := hz i i
    linarith
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨fun i j => ?_, fun x => ?_⟩
  · have hj := least j
    have hgj : 0 ≤ g * Y j j := mul_nonneg hg (h0.le.trans hj)
    push_cast
    refine Fin.cases ?_ (fun j => ?_) j hj hgj <;> refine Fin.cases ?_ (fun i =>
      ?_) i <;> intro hj hgj
    · rw [abs_of_pos h0]
      linarith
    · rw [h.apply 0 i.succ]
      linarith [size i]
    · linarith [size j]
    · have := mul_le_mul_of_nonneg_left (up j) hg
      rw [hz i j]
      linarith [abs_add_le (schurComplement Y i j) (Y 0 i.succ * Y 0 j.succ / Y 0 0), k.size i j,
        hq i j]
  · have form := k.form (Fin.tail x)
    rw [form_eq_schurComplement h h0.ne', Fin.sum_univ_succ]
    change ∑ i : Fin g, schurComplement Y i i * x i.succ ^ 2 ≤ _ at form
    set c := ∑ i : Fin g, Y 0 i.succ / Y 0 0 * x i.succ with hc
    set s := ∑ i : Fin g, schurComplement Y i i * x i.succ ^ 2 with hs
    set d := ∑ i : Fin g, Y i.succ i.succ * x i.succ ^ 2 with hd
    have a1 : 3 * d ≤ 4 * s := by
      rw [hd, hs, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by nlinarith [lo i, sq_nonneg (x i.succ)]
    have a2 : Y 0 0 * ∑ i : Fin g, x i.succ ^ 2 ≤ d := by
      rw [hd, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (least _) (sq_nonneg _)
    have a3 : c ^ 2 ≤ g / 4 * ∑ i : Fin g, x i.succ ^ 2 := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (by
        positivity))
      have b : ∀ i : Fin g, (Y 0 i.succ / Y 0 0) ^ 2 ≤ 1 / 4 := fun i => by
        rw [div_pow, div_le_iff₀ (by positivity), ← sq_abs]
        nlinarith [size i, abs_nonneg (Y 0 i.succ)]
      refine (Finset.sum_le_sum fun i _ => b i).trans (le_of_eq ?_)
      simp [div_eq_mul_inv]
    have a4 : Y 0 0 * c ^ 2 ≤ g / 4 * d := by
      have := mul_le_mul_of_nonneg_left a3 h0.le
      have := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℝ) ≤ g / 4)
      linarith
    have d0 : 0 ≤ d := le_trans (by positivity) a2
    have a5 : g * (3 * d) ≤ g * (4 * s) := mul_le_mul_of_nonneg_left a1 hg
    have a6 : 0 ≤ g * s := mul_nonneg hg (by linarith)
    have a7 := mul_le_mul_of_nonneg_left form (by positivity : (0 : ℝ) ≤ g + 2)
    have a8 : (2 : ℝ) ≤ (g + 1 + 1).factorial := by
      exact_mod_cast le_trans (by omega) (Nat.self_le_factorial (g + 1 + 1))
    have a9 := mul_le_mul_of_nonneg_right a8 (by positivity : 0 ≤ Y 0 0 * (x 0 + c) ^ 2)
    have b0 : Y 0 0 * x 0 ^ 2 ≤ 2 * (Y 0 0 * (x 0 + c) ^ 2) + 2 * (Y 0 0 * c ^ 2) := by
      nlinarith [mul_nonneg h0.le (sq_nonneg (x 0 + 2 * c))]
    have b1 : (((g + 1 + 1).factorial : ℕ) : ℝ) = (g + 2) * (g + 1).factorial := by
      rw [Nat.factorial_succ (g + 1)]
      push_cast
      ring
    rw [mul_add]
    nth_rewrite 2 [b1]
    linarith

end Abc.ThetaBound

namespace Abc.ThetaBound

open Matrix Complex

variable {g : ℕ}

private theorem inBasis_apply {ν : Type} [Fintype ν] [DecidableEq ν] (U : GL ν ℤ) (Y : Matrix ν ν ℝ)
    (i j : ν) :
    inBasis U Y i j = ∑ a, ∑ b, (U : Matrix ν ν ℤ) a i * Y a b * (U : Matrix ν ν ℤ) b j := by
  rw [Finset.sum_comm]
  simp [inBasis, mul_apply, Finset.sum_mul]

private def liftMatrix (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ :=
  of (Fin.cons (Fin.cons 1 r) fun i => Fin.cons 0 (W i))

private theorem det_liftMatrix (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    (liftMatrix r W).det = W.det := by
  have e : (liftMatrix r W).submatrix Fin.succ Fin.succ = W := by
    ext i j
    simp [liftMatrix]
  rw [det_succ_column_zero, Fin.sum_univ_succ, Fin.succAbove_zero, e]
  simp [liftMatrix]

theorem exists_lift {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (h : Y.IsSymm) (h0 : 0 < Y 0 0)
    (W : GL (Fin g) ℤ) :
    ∃ U : GL (Fin (g + 1)) ℤ, inBasis U Y 0 0 = Y 0 0 ∧
      (∀ i : Fin g, |inBasis U Y 0 i.succ| ≤ Y 0 0 / 2) ∧
      schurComplement (inBasis U Y) = inBasis W (schurComplement Y) := by
  set c : Fin g → ℝ := fun j => ∑ k, Y 0 k.succ * (W : Matrix (Fin g) (Fin g) ℤ) k j with hc
  set r : Fin g → ℤ := fun j => -round (c j / Y 0 0) with hr
  have hdet : IsUnit (liftMatrix r (W : Matrix (Fin g) (Fin g) ℤ)) := by
    rw [isUnit_iff_isUnit_det, det_liftMatrix, ← isUnit_iff_isUnit_det]
    exact W.isUnit
  obtain ⟨U, hU⟩ := hdet
  have hs : ∀ k : Fin g, Y k.succ 0 = Y 0 k.succ := fun k => h.apply _ _
  have e0 : inBasis U Y 0 0 = Y 0 0 := by
    simp [inBasis_apply, hU, liftMatrix, Fin.sum_univ_succ]
  have e1 : ∀ j : Fin g, inBasis U Y 0 j.succ = Y 0 0 * r j + c j := fun j => by
    simp [inBasis_apply, hU, liftMatrix, Fin.sum_univ_succ, hc]
  have e2 : ∀ i j : Fin g, inBasis U Y i.succ j.succ = r i * (Y 0 0 * r j + c j) + c i * r j +
      ∑ a, ∑ b, (W : Matrix (Fin g) (Fin g) ℤ) a i * Y a.succ b.succ *
        (W : Matrix (Fin g) (Fin g) ℤ) b j := by
    intro i j
    have a1 : ∑ k, r i * Y 0 k.succ * (W : Matrix (Fin g) (Fin g) ℤ) k j = r i * c j := by
      simp only [hc, Finset.mul_sum, mul_assoc]
    have a2 : ∑ k, (W : Matrix (Fin g) (Fin g) ℤ) k i * Y 0 k.succ * r j = c i * r j := by
      simp only [hc, Finset.sum_mul, mul_comm (Y _ _)]
    simp only [inBasis_apply, hU, liftMatrix, Fin.sum_univ_succ, of_apply, Fin.cons_zero,
      Fin.cons_succ, hs,
      Finset.sum_add_distrib, a1, a2]
    ring
  refine ⟨U, e0, fun i => ?_, ?_⟩
  · have : Y 0 0 * r i + c i = Y 0 0 * (c i / Y 0 0 - round (c i / Y 0 0)) := by
      simp only [hr, Int.cast_neg]
      field_simp
      ring
    rw [e1, this, abs_mul, abs_of_pos h0, div_eq_mul_one_div (Y 0 0) 2]
    exact mul_le_mul_of_nonneg_left (abs_sub_round _) h0.le
  · ext i j
    have e3 : inBasis W (schurComplement Y) i j = ∑ a, ∑ b,
      (W : Matrix (Fin g) (Fin g) ℤ) a i * Y a.succ b.succ *
        (W : Matrix (Fin g) (Fin g) ℤ) b j - c i * c j / Y 0 0 := by
      simp only [inBasis_apply, schurComplement, of_apply, hc, Finset.sum_mul_sum, Finset.sum_div,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e3, schurComplement, of_apply, e0, e1, e1, e2]
    field_simp
    ring

theorem exists_hermiteReduced {Y : Matrix (Fin g) (Fin g) ℝ} (h : Y.PosDef) :
    ∃ U : GL (Fin g) ℤ, HermiteReduced (inBasis U Y) := by
  induction g with
  | zero => exact ⟨1, fun i => i.elim0, fun x => by simp⟩
  | succ g ih =>
    obtain ⟨U, hU⟩ := exists_minimal_basis h 0
    have hp := posDef_inBasis h U
    have h0 : 0 < inBasis U Y 0 0 := hp.diag_pos
    obtain ⟨W, hW⟩ := ih (posDef_schurComplement hp)
    obtain ⟨T, e0, e1, e2⟩ := exists_lift (isHermitian_iff_isSymm.1 hp.isHermitian) h0 W
    have hT := posDef_inBasis hp T
    refine ⟨U * T, ?_⟩
    rw [inBasis_mul]
    refine HermiteReduced.of_schurComplement (isHermitian_iff_isSymm.1 hT.isHermitian) hT.diag_pos
      (fun i => ?_)
      (fun i => e0 ▸ e1 i) (e2 ▸ hW)
    rw [e0, ← inBasis_mul]
    exact hU _ i

end Abc.ThetaBound
