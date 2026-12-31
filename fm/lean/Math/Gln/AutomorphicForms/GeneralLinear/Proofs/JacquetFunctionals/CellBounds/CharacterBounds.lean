import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.CellBounds.InductionStep

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CellWordDerivatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem mul_ur_val_apply_succ (g : GL (Fin (n + 1)) 𝕜) (y : Fin n → 𝕜) (a : Fin (n + 1)) (b : Fin n) :
    (g * ur y).val a b.succ = g.val a b.succ + g.val a 0 * y b := by
  rw [Units.val_mul, Matrix.mul_apply]
  simp only [(JacquetUnipotentRow.main 𝕜 n).1, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.cases_succ]
theorem ur_mul_val_succ_apply (g : GL (Fin (n + 1)) 𝕜) (y : Fin n → 𝕜) (a : Fin n) (b : Fin (n + 1)) :
    (ur y * g).val a.succ b = g.val a.succ b := by
  rw [Units.val_mul, Matrix.mul_apply]
  simp [(JacquetUnipotentRow.main 𝕜 n).1, Fin.succ_ne_zero]

theorem Bn_one_add_chh_of_norm_cx_le {x : GL (Fin (n + 1)) 𝕜} (h0 : x.val (Fin.last n) 0 ≠ 0) (hx : HasEntriesBoundedBy 1 x) {r : ℝ} (hr : ∀ j, ‖cx x j‖ ≤ r) : HasEntriesBoundedBy (1 + r) (chh x) := by
  obtain ⟨-, -, u3, u4, u5, u6, u7⟩ := JacquetUnipotentRow.main 𝕜 n
  have r0 : 0 ≤ r ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inr h
    · exact Or.inl ((norm_nonneg _).trans (hr ⟨0, h⟩))
  set p := x * (ur (cx x))⁻¹ * (sg (n + 1))⁻¹ with hp
  have e1 : ∀ a (b : Fin n), p.val a b.castSucc = x.val a b.succ - x.val a 0 * cx x b := by
    intro a b
    rw [hp, u4, u3, mul_ur_val_apply_succ]; simp [sub_eq_add_neg]
  have e2 : ∀ (a : Fin n) b, p⁻¹.val a.castSucc b = x⁻¹.val a.succ b := by
    intro a b
    rw [hp]; simp only [_root_.mul_inv_rev, inv_inv]
    rw [u6, ur_mul_val_succ_apply]
  have e3 : ∀ b : Fin n, p.val (Fin.last n) b.castSucc = 0 := by
    intro b; rw [e1, cx]; field_simp; ring
  have km : (of fun a b : Fin n => p⁻¹.val a.castSucc b.castSucc) * (of fun a b : Fin n => p.val a.castSucc b.castSucc) = 1 := by
    ext a b
    have : (p⁻¹ * p).val a.castSucc b.castSucc = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) a.castSucc b.castSucc := by rw [inv_mul_cancel]; rfl
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, e3, mul_zero, add_zero] at this
    rw [Matrix.mul_apply]
    simpa [Matrix.one_apply] using this
  have iu : IsUnit (of fun a b : Fin n => p.val a.castSucc b.castSucc) := IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 km)
  have cv : (chh x).val = of fun a b : Fin n => p.val a.castSucc b.castSucc := by
    unfold chh gm
    rw [dif_pos iu]; rfl
  have ci : (chh x)⁻¹.val = of fun a b : Fin n => p⁻¹.val a.castSucc b.castSucc := by
    rw [← cv] at km
    exact (Units.eq_inv_of_mul_eq_one_right km).symm
  intro a b
  have r0' : 0 ≤ r := by
    rcases r0 with h | h
    · exact h
    · subst h; exact a.elim0
  constructor
  · rw [cv, of_apply, e1]
    calc _ ≤ ‖x.val a.castSucc b.succ‖ + ‖x.val a.castSucc 0 * cx x b‖ := norm_sub_le _ _
      _ ≤ 1 + 1 * r := by
        rw [norm_mul]
        exact add_le_add (hx _ _).1 (mul_le_mul (hx _ _).1 (hr b) (norm_nonneg _) zero_le_one)
      _ = 1 + r := by ring
  · have : (chh x).inv a b = x.inv a.succ b.castSucc := by
      change (chh x)⁻¹.val a b = x⁻¹.val _ _
      rw [ci, of_apply, e2]
    rw [this]
    linarith [(hx a.succ b.castSucc).2]

theorem det_bd {m : ℕ} {A : Matrix (Fin m) (Fin m) 𝕜} {C : ℝ} (h : ∀ a b, ‖A a b‖ ≤ C) : ‖A.det‖ ≤ m.factorial * C ^ m := by
  have := Matrix.det_le (abv := NormedField.toAbsoluteValue 𝕜) (A := A) (x := C) h
  simp only [nsmul_eq_mul, Fintype.card_fin] at this
  exact this

theorem log_bd {a c : ℝ} (a0 : 0 < a) (h1 : a ≤ c) (h2 : a⁻¹ ≤ c) : |Real.log a| ≤ Real.log c := by
  rw [abs_le]
  refine ⟨?_, Real.log_le_log a0 h1⟩
  have := Real.log_le_log (inv_pos.2 a0) h2
  rw [Real.log_inv] at this; linarith

theorem mp_bd {t : 𝕜} {c : ℝ} (t0 : t ≠ 0) (h1 : ‖t‖ ≤ c) (h2 : ‖t‖⁻¹ ≤ c) (s : ℂ) : ‖mp t s‖ ≤ Real.exp (‖s‖ * (dd 𝕜 * Real.log c)) := by
  rw [mp, Complex.norm_exp]
  apply Real.exp_le_exp.2
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, md, Real.log_pow, Complex.norm_real, norm_mul, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (log_bd (norm_pos_iff.2 t0) h1 h2) (Nat.cast_nonneg _)) (norm_nonneg _)

theorem cc_norm (t : 𝕜) : ‖cc t‖ = ‖t‖ := by
  have h1 : ‖t‖ = √(RCLike.re t * RCLike.re t + RCLike.im t * RCLike.im t) := by rw [← RCLike.normSq_apply, RCLike.sqrt_normSq_eq_norm]
  rw [h1, Complex.norm_eq_sqrt_sq_add_sq]
  simp [cc, sq]

theorem norm_archimedeanChar_le_exp {t : 𝕜ˣ} {c : ℝ} (h1 : ‖t.val‖ ≤ c) (h2 : ‖t.val‖⁻¹ ≤ c) (e : CharacterEntry) : ‖ch e t‖ ≤ Real.exp (‖e.2‖ * (dd 𝕜 * Real.log c)) := by
  have : ‖(cc t.val / ‖t.val‖) ^ e.1‖ = 1 := by
    rw [norm_zpow, norm_div, cc_norm, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 t.ne_zero), _root_.one_zpow]
  rw [ArchimedeanWhittaker.ch, norm_mul, this, one_mul]
  exact mp_bd t.ne_zero h1 h2 e.2

end GeneralLinearForms.Proofs₂.CellWordDerivatives
