import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.Defs

open Matrix
open scoped Classical

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Hk
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.ConverseTheoremPreliminaries (wl)
variable {R : Type} [CommRing R] {r : ℕ}

structure Block (p : Fin (r + 1)) (j : GL (Fin r) R →* GL (Fin (r + 1)) R) : Prop where
  inn : ∀ h a b, (j h).val (p.succAbove a) (p.succAbove b) = h.val a b
  out : ∀ h a b, a = p ∨ b = p → (j h).val a b = if a = b then 1 else 0
  nxt : ∀ a b : Fin r, (p.succAbove a).val + 1 = (p.succAbove b).val ↔ a.val + 1 = b.val

lemma block_up : Block (Fin.last r) (up (R := R) r.le_succ) where
  inn h a b := by
    show (1 + inc R (r + 1) r * (h.val - 1) * (inc R (r + 1) r)ᵀ : Matrix _ _ R) _ _ = _
    simp [mul_apply, inc, one_apply, Fin.val_inj]
  out h a b e := by
    show (1 + inc R (r + 1) r * (h.val - 1) * (inc R (r + 1) r)ᵀ : Matrix _ _ R) _ _ = _
    have z : ∀ c : Fin r, ¬r = c.val := fun c => c.2.ne'
    obtain rfl | rfl := e <;> simp [mul_apply, inc, one_apply, z]
  nxt a b := by simp

lemma longWeyl_conj_apply {n : ℕ} (g : GL (Fin n) R) (a b) : (wl n * g * (wl n)⁻¹).val a b = g.val a.rev b.rev := by
  show ((1 : Matrix _ _ R).submatrix Fin.revPerm (Equiv.refl (Fin n)) * g.val * (1 : Matrix _ _ R).submatrix (Equiv.refl (Fin n)) Fin.revPerm : Matrix _ _ R) a b = _
  simp [mul_apply, one_apply]

def down (r : ℕ) : GL (Fin r) R →* GL (Fin (r + 1)) R := (MulAut.conj (wl (r + 1) * up r.le_succ (wl r))).toMonoidHom.comp (up r.le_succ)
lemma down_mul (h : GL (Fin r) R) : down r h * (wl (r + 1) * up r.le_succ (wl r)) = wl (r + 1) * up r.le_succ (wl r) * up r.le_succ h :=
  inv_mul_cancel_right _ _
lemma down_val (h : GL (Fin r) R) (a b) : (down r h).val a b = (up r.le_succ (wl r * h * (wl r)⁻¹)).val a.rev b.rev := by
  rw [← longWeyl_conj_apply, eq_mul_inv_of_mul_eq (down_mul h)]
  simp only [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc]

lemma block_down : Block 0 (down (R := R) r) where
  inn h a b := by
    have := block_up.inn (wl r * h * (wl r)⁻¹) a.rev b.rev
    rw [longWeyl_conj_apply, Fin.rev_rev, Fin.rev_rev, Fin.succAbove_last] at this
    rw [down_val, Fin.succAbove_zero, Fin.rev_succ, Fin.rev_succ, this]
  out h a b e := by
    rw [down_val, block_up.out _ _ _ (e.imp (fun e => by rw [e, Fin.rev_zero]) fun e => by rw [e, Fin.rev_zero])]
    simp only [Fin.rev_inj]
  nxt a b := by simp

variable {p : Fin (r + 1)} {j : GL (Fin r) R →* GL (Fin (r + 1)) R}
lemma Block.all (B : Block p j) (h) (P : Fin (r + 1) → Fin (r + 1) → R → Prop) (h1 : ∀ a b, a = p ∨ b = p → P a b (if a = b then 1 else 0))
    (h2 : ∀ a b, P (p.succAbove a) (p.succAbove b) (h.val a b)) (a b) : P a b ((j h).val a b) := by
  by_cases e : a = p ∨ b = p
  · rw [B.out h a b e]; exact h1 a b e
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (not_or.1 e).1
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (not_or.1 e).2
    rw [B.inn]; exact h2 a b

lemma Block.uni (B : Block p j) {y} (u : Uni y) : Uni (j y) :=
  B.all y (fun a b x => b ≤ a → x = if a = b then 1 else 0) (fun _ _ _ _ => rfl) fun a b l => by
    rw [u a b (Fin.succAbove_le_succAbove_iff.1 l)]; simp only [Fin.succAbove_right_inj]

lemma Block.sup_eq (B : Block p j) (y) : sup 0 (j y) = sup 0 y := by
  have z : ∀ a b : Fin (r + 1), a = p ∨ b = p → (if 0 ≤ a.val ∧ a.val + 1 = b.val then (j y).val a b else 0) = 0 := fun a b e =>
    ite_eq_right_iff.2 fun l => by rw [B.out y a b e, ite_eq_right]; rintro rfl; omega
  rw [sup, sup, Fin.sum_univ_succAbove _ p, Finset.sum_eq_zero fun b _ => z p b (.inl rfl), zero_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_succAbove _ p, z _ p (.inr rfl), zero_add]
  simp only [B.inn, B.nxt, Nat.zero_le]

lemma Block.block_diag_eq (B : Block p j) {t : Fin r → Rˣ} {t' : Fin (r + 1) → Rˣ} (h : t' p = 1) (h' : ∀ a, t' (p.succAbove a) = t a) : j (dg t) = dg t' :=
  Units.ext (Matrix.ext (B.all (dg t) (fun a b x => x = (dg t').val a b)
    (fun a b e => by
      simp only [dg, diagonal_apply]
      split_ifs with l
      · subst l; rw [or_self_iff.1 e, h, Units.val_one]
      · rfl)
    fun a b => by simp only [dg, diagonal_apply, h', Fin.succAbove_right_inj]))

lemma twoRho_snoc (l : Fin r → ℤ) : twoRhoPairing (Fin.snoc l 0 : Fin (r + 1) → ℤ) = twoRhoPairing l + ∑ i, l i := by
  simp only [twoRhoPairing, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero, ← Finset.sum_add_distrib, Fin.val_castSucc]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring
lemma twoRho_cons (l : Fin r → ℤ) : twoRhoPairing l = twoRhoPairing (Fin.cons 0 l : Fin (r + 1) → ℤ) + ∑ i, l i := by
  simp only [twoRhoPairing, Fin.sum_univ_succ, Fin.cons_succ, Fin.cons_zero, mul_zero, zero_add, ← Finset.sum_add_distrib, Fin.val_succ]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

lemma pow_half {x : ℝ} (h : 0 < x) (e : ℕ) : ((x ^ ((e : ℝ) * (1 - r / 2)) : ℝ) : ℂ) * ((√x : ℝ) : ℂ) ^ ((e : ℤ) * (r - 1)) = ((√x : ℝ) : ℂ) ^ e := by
  rw [← Complex.ofReal_zpow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul h.le,
    ← Real.rpow_mul h.le, ← Real.rpow_add h]
  congr 2
  push_cast
  ring

lemma near_one {x s : ℝ} (h : 1 < x) (hs : 1 < s) : ‖(x : ℂ) ^ (-(s : ℂ)) - (((√x : ℝ) : ℂ) ^ 2)⁻¹‖ ≤ s - 1 := by
  have h0 : 0 < x := by linarith
  have l := Real.log_pos h
  have e : x ^ (-s) = Real.exp (-((s - 1) * Real.log x)) * x⁻¹ := by
    rw [← Real.exp_log (inv_pos.2 h0), ← Real.exp_add, Real.rpow_def_of_pos h0, Real.log_inv]; congr 1; ring
  have a := Real.add_one_le_exp (-((s - 1) * Real.log x))
  have b : Real.exp (-((s - 1) * Real.log x)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) l.le))
  have c := mul_le_mul_of_nonneg_left (Real.log_le_self h0.le) (sub_pos.2 hs).le
  rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow h0.le, ← Complex.ofReal_pow, Real.sq_sqrt h0.le, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, e, ← sub_one_mul, abs_mul, abs_of_pos (inv_pos.2 h0), abs_of_nonpos (by linarith), mul_inv_le_iff₀ h0]
  linarith

lemma le_exp (x M : ℝ) (h : 0 ≤ x) (C : ℕ) : ∃ D : ℕ, C ≤ D ∧ ∀ j j' : ℕ, 1 ≤ j → j' ≤ 2 * j → 2 ^ r * x ^ (r * j') * M ≤ Real.exp (D * j) := by
  obtain ⟨A, hA⟩ := exists_nat_ge (2 ^ r * M)
  obtain ⟨B, hB⟩ := exists_nat_ge x
  have e : ∀ n : ℕ, (n : ℝ) ≤ Real.exp n := fun n => by linarith [Real.add_one_le_exp (n : ℝ)]
  refine ⟨C + A + B * r * 2, by omega, fun j j' a b => ?_⟩
  rw [mul_right_comm]
  refine (mul_le_mul (hA.trans (e A)) (pow_le_pow_left₀ h (hB.trans (e B)) _) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  norm_cast
  nlinarith [Nat.mul_le_mul_left (r * B) b, Nat.mul_le_mul_left A a, Nat.zero_le (C * j)]

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Hk
