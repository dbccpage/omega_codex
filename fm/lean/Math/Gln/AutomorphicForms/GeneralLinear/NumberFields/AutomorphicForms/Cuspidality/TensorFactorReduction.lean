import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.TensorPowers
open Matrix Finset
open LanglandsGroupTheory.Statement (symmetric exterior)
open LanglandsGroupTheory.Forms (tensorPower)
open Equiv (Perm)
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Twisted
open scoped ComplexOrder
namespace Ten
variable {k n : ℕ} {b : Bool}
theorem sum_cons' (f : (Fin (k + 1) → Fin n) → ℂ) : ∑ t, f t = ∑ a, ∑ u, f (Fin.cons a u) := by
  rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]; rfl
def pre (X : ComplexSquareMatrix₅ n) : TensorPowerOperator k n →ₗ[ℂ] TensorPowerOperator (k + 1) n where
  toFun B := of fun s t => X (s 0) (t 0) * B (Fin.tail s) (Fin.tail t)
  map_add' A B := by ext; simp [mul_add]
  map_smul' c B := by ext; simp [mul_left_comm]
theorem pre_apply (X : ComplexSquareMatrix₅ n) (B : TensorPowerOperator k n) (s t) : pre X B s t = X (s 0) (t 0) * B (Fin.tail s) (Fin.tail t) := rfl
theorem pre_mul (X Y : ComplexSquareMatrix₅ n) (A B : TensorPowerOperator k n) : pre X A * pre Y B = pre (X * Y) (A * B) := by
  ext s t
  simp only [mul_apply, pre_apply, sum_cons', Fin.cons_zero, Fin.tail_cons, sum_mul_sum, mul_mul_mul_comm]
theorem tensorPower_succ_eq_pre (X : ComplexSquareMatrix₅ n) : tensorPower (k + 1) X = pre X (tensorPower k X) := by
  ext s t; rw [tensorPower_apply, Fin.prod_univ_succ]; rfl
theorem pre_conjTranspose (X : ComplexSquareMatrix₅ n) (A : TensorPowerOperator k n) : (pre X A)ᴴ = pre Xᴴ Aᴴ := by
  ext s t; simp [pre_apply]
theorem trace_pre (X : ComplexSquareMatrix₅ n) (A : TensorPowerOperator k n) : (pre X A).trace = X.trace * A.trace := by
  simp only [trace, Matrix.diag, pre_apply, sum_cons', Fin.cons_zero, Fin.tail_cons, sum_mul_sum]
def up (e : Perm (Fin k)) : Perm (Fin (k + 1)) := Perm.decomposeFin.symm (0, e)
theorem sign_up (e : Perm (Fin k)) : sg b (up e) = sg b e := by cases b <;> simp [sg, up]
theorem slot_up (e : Perm (Fin k)) : slot n (up e) = pre 1 (slot n e) := by
  ext s t
  have : s = t ∘ up e ↔ s 0 = t 0 ∧ Fin.tail s = Fin.tail t ∘ e := by simp [funext_iff, Fin.forall_fin_succ, up, Fin.tail]
  simp only [pre_apply, slot, of_apply, one_apply, this, ite_zero_mul_ite_zero, mul_one]
theorem exists_up {σ : Perm (Fin (k + 1))} (h : σ 0 = 0) : ∃ e, σ = up e := by
  obtain ⟨⟨p, e⟩, rfl⟩ := Perm.decomposeFin.symm.surjective σ
  obtain rfl : p = 0 := by simpa using h
  exact ⟨e, rfl⟩
theorem slot_Q {σ : Perm (Fin (k + 1))} (h : σ 0 = 0) : slot n σ * pre 1 (proj b k n) = sg b σ • pre 1 (proj b k n) := by
  obtain ⟨e, rfl⟩ := exists_up h
  rw [slot_up, pre_mul, slot_proj, map_smul, sign_up, mul_one]
theorem Q_slot {σ : Perm (Fin (k + 1))} (h : σ 0 = 0) : pre 1 (proj b k n) * slot n σ = sg b σ • pre 1 (proj b k n) := by
  obtain ⟨e, rfl⟩ := exists_up h
  rw [slot_up, pre_mul, proj_slot, map_smul, sign_up, mul_one]
theorem Q_Q : pre 1 (proj b k n) * pre 1 (proj b k n) = pre 1 (proj b k n) := by rw [pre_mul, proj_proj, mul_one]
theorem pre_one_proj_conjTranspose : (pre 1 (proj b k n))ᴴ = pre 1 (proj b k n) := by rw [pre_conjTranspose, proj_conjTranspose, conjTranspose_one]
theorem Q_proj : pre 1 (proj b k n) * proj b (k + 1) n = proj b (k + 1) n := by
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [proj_eq (k := k), map_smul, map_sum, smul_mul_assoc, sum_mul]
  simp only [map_smul, ← slot_up, smul_mul_assoc, slot_proj, sign_up, smul_smul, symmetrizerSign_mul_self, one_smul, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, inv_mul_cancel₀ this]
theorem proj_Q : proj b (k + 1) n * pre 1 (proj b k n) = proj b (k + 1) n := by
  simpa only [conjTranspose_mul, pre_one_proj_conjTranspose, proj_conjTranspose] using congrArg conjTranspose (Q_proj (b := b) (k := k) (n := n))
abbrev ex (k : ℕ) : Perm (Fin (k + 2)) := Equiv.swap 0 1
theorem proj_succ : ((k : ℂ) + 2) • proj b (k + 2) n = pre 1 (proj b (k + 1) n) * (1 + (((k : ℂ) + 1) * sg b (ex k)) • slot n (ex k)) * pre 1 (proj b (k + 1) n) := by
  set Q : TensorPowerOperator (k + 2) n := pre 1 (proj b (k + 1) n)
  have h : ∀ σ : Perm (Fin (k + 2)), Q * (sg b σ • slot n σ) * Q = if σ 0 = 0 then Q else sg b (ex k) • (Q * slot n (ex k) * Q) := fun σ => by
    split_ifs with h
    · rw [mul_smul_comm, Q_slot h, smul_smul, symmetrizerSign_mul_self, one_smul, Q_Q]
    · have h1 : Equiv.swap 1 (σ 0) 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by simp) (Ne.symm h)
      have h2 : (ex k * (Equiv.swap 1 (σ 0) * σ)) 0 = 0 := by simp
      have e : σ = Equiv.swap 1 (σ 0) * (ex k * (ex k * (Equiv.swap 1 (σ 0) * σ))) := by simp
      generalize ex k * (Equiv.swap 1 (σ 0) * σ) = g at h2 e
      generalize Equiv.swap 1 (σ 0) = f at h1 e
      rw [e, ← slot_slot, ← slot_slot, mul_smul_comm, smul_mul_assoc, ← mul_assoc Q, ← mul_assoc Q, Q_slot h2, mul_assoc _ (slot n f), slot_Q h1, slotPermutation_mul, slotPermutation_mul]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      linear_combination sg b (ex k) * sg b g * sg b g * symmetrizerSign_mul_self (b := b) f + sg b (ex k) * symmetrizerSign_mul_self (b := b) g
  have f : ((k + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (k + 1).factorial_ne_zero
  have f' : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
  rw [← proj_Q, ← Q_proj, proj_eq (k := k + 2), mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul, sum_congr rfl fun σ _ => h σ, ← Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Perm.decomposeFin_symm_apply_zero, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, ← smul_sum]
  rw [Fin.sum_univ_succ]
  simp only [if_true, Fin.succ_ne_zero, if_false, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_add, add_mul Q, mul_one, mul_smul_comm, smul_mul_assoc]
  rw [Q_Q, Nat.factorial_succ (k + 1)]
  push_cast
  rw [show (k : ℂ) + 1 + 1 = k + 2 by ring, mul_inv, inv_mul_cancel_right₀ f, mul_inv_cancel₀ f', one_smul]
theorem cons_ex (a c : Fin n) (u : Fin k → Fin n) : (Fin.cons a (Fin.cons c u) : Fin (k + 2) → Fin n) ∘ ex k = Fin.cons c (Fin.cons a u) := by
  ext1 i
  refine Fin.cases (by simp) (fun i => Fin.cases (by simp) (fun i => ?_) i) i
  rw [Function.comp, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one _)]; rfl
theorem trace_ex (C : TensorPowerOperator (k + 1) n) : (pre 1 C * slot n (ex k)).trace = C.trace := by
  simp only [trace, Matrix.diag, mul_slot, sum_cons', cons_ex, pre_apply, Fin.cons_zero, Fin.tail_cons, one_apply, ← mul_sum]
  simp
theorem trace_ex_ex (B : TensorPowerOperator (k + 1) n) : 0 ≤ (slot n (ex k) * (pre 1 B * slot n (ex k)) * (pre 1 B)ᴴ).trace := by
  have : (slot n (ex k) * (pre 1 B * slot n (ex k)) * (pre 1 B)ᴴ).trace = ∑ u, ∑ u', (∑ a, B (Fin.cons a u) (Fin.cons a u')) * star (∑ a, B (Fin.cons a u) (Fin.cons a u')) := by
    rw [trace]
    simp only [Matrix.diag, mul_apply (N := (pre 1 B)ᴴ), slot_mul, mul_slot, Equiv.swap_inv, sum_cons', cons_ex, conjTranspose_apply, pre_apply, Fin.cons_zero, Fin.tail_cons, one_apply,
      star_sum, sum_mul_sum]
    simp only [ite_mul, one_mul, zero_mul, apply_ite star, star_zero, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, if_true]
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1), fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
  rw [this]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_star_self_nonneg _
theorem down_zero (hn : 0 < n) (hb : b = false → 2 * (k + 1) < n) {B : TensorPowerOperator (k + 1) n} (h1 : proj b _ n * B = B) (h2 : B * proj b _ n = B) (h : proj b _ n * pre 1 B * proj b _ n = 0) : B = 0 := by
  have l : pre 1 (proj b _ n) * pre 1 B = pre 1 B := by rw [pre_mul, h1, mul_one]
  have r : pre 1 B * pre 1 (proj b _ n) = pre 1 B := by rw [pre_mul, h2, mul_one]
  have l' := congrArg conjTranspose l
  have r' := congrArg conjTranspose r
  rw [conjTranspose_mul, pre_one_proj_conjTranspose] at l' r'
  have t0 : (pre 1 B * (pre 1 B)ᴴ).trace = n * (B * Bᴴ).trace := by rw [pre_conjTranspose, pre_mul, trace_pre]; simp
  have t1 : (slot n (ex k) * (pre 1 B * (pre 1 B)ᴴ)).trace = (B * Bᴴ).trace := by rw [trace_mul_comm, pre_conjTranspose, pre_mul, conjTranspose_one, mul_one, trace_ex]
  have t2 : (pre 1 B * (slot n (ex k) * (pre 1 B)ᴴ)).trace = (B * Bᴴ).trace := by
    rw [← mul_assoc, trace_mul_cycle, pre_conjTranspose, pre_mul, conjTranspose_one, mul_one, trace_ex, trace_mul_comm]
  have t3 := trace_ex_ex B
  have z : (((k : ℂ) + 2) • proj b (k + 2) n * pre 1 B * ((k : ℂ) + 2) • proj b (k + 2) n * (pre 1 B)ᴴ).trace = 0 := by
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, h]; simp
  rw [proj_succ] at z
  generalize pre 1 (proj b (k + 1) n) = Q at *
  generalize pre 1 B = L at *
  generalize slot n (ex k) = s at *
  simp only [mul_assoc] at z t3
  rw [r', ← mul_assoc L, r, ← mul_assoc Q L, l, trace_mul_comm] at z
  simp only [mul_assoc, l'] at z
  simp only [add_mul (1 : TensorPowerOperator (k + 2) n), mul_add, one_mul, smul_mul_assoc, mul_smul_comm, trace_add, trace_smul, smul_eq_mul, t0, t1, t2] at z
  have p := (posSemidef_self_mul_conjTranspose B).trace_nonneg
  rw [← trace_mul_conjTranspose_self_eq_zero_iff]
  have re : ∀ {w : ℂ}, 0 ≤ w → ∃ x : ℝ, 0 ≤ x ∧ x = w := fun h => ⟨_, (Complex.nonneg_iff.1 h).1, Complex.ext rfl (Complex.nonneg_iff.1 h).2⟩
  obtain ⟨x, hx, ex'⟩ := re p
  obtain ⟨y, hy, ey⟩ := re t3
  rw [← ex', ← ey, symmetrizerSign_swap (by simp)] at z
  rw [← ex']
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have q : 0 ≤ ((k : ℝ) + 1) ^ 2 * y := by positivity
  cases b
  · have : 2 * ((k : ℝ) + 1) < n := by exact_mod_cast hb rfl
    have z' : ((n : ℝ) - 2 * (k + 1)) * x + (k + 1) ^ 2 * y = 0 := by
      apply Complex.ofReal_injective; push_cast; simp at z; linear_combination z
    exact_mod_cast le_antisymm (by nlinarith) hx
  · have z' : ((n : ℝ) + 2 * (k + 1)) * x + (k + 1) ^ 2 * y = 0 := by
      apply Complex.ofReal_injective; push_cast; simp at z; linear_combination z
    exact_mod_cast le_antisymm (by nlinarith) hx
end Ten
end GeneralLinearForms.Cuspidal
