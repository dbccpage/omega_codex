import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HermiteNormalForm.LastColumn

open Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermiteNormalFormExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {F : Type} [NormedField F] [IsUltrametricDist F] {n : ℕ}

def FirstRowMatrix₇ (r : Fin n → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F := of fun a b => if a = 0 then (Fin.cases 0 r b : F) else 0

theorem Ar_apply_zero_column (r : Fin n → F) (a : Fin (n + 1)) : FirstRowMatrix₇ r a 0 = 0 := by simp [FirstRowMatrix₇]
theorem Ar_apply_succ_column (r : Fin n → F) (a : Fin (n + 1)) (c : Fin n) : FirstRowMatrix₇ r a c.succ = if a = 0 then r c else 0 := by simp [FirstRowMatrix₇]
theorem Ar_apply_succ_row (r : Fin n → F) (c : Fin n) (b : Fin (n + 1)) : FirstRowMatrix₇ r c.succ b = 0 := by simp [FirstRowMatrix₇, Fin.succ_ne_zero]

theorem Ar_mul_apply (r : Fin n → F) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (a b : Fin (n + 1)) :
    (FirstRowMatrix₇ r * X) a b = if a = 0 then ∑ c, r c * X c.succ b else 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Ar_apply_zero_column, zero_mul, zero_add]
  simp only [Ar_apply_succ_column]
  split_ifs <;> simp

theorem Ar_mul_self_eq_zero (r : Fin n → F) : FirstRowMatrix₇ r * FirstRowMatrix₇ r = 0 := by
  ext a b
  rw [Ar_mul_apply]
  simp [Ar_apply_succ_row]

def V (r : Fin n → F) : GL (Fin (n + 1)) F :=
  ⟨1 + FirstRowMatrix₇ r, 1 - FirstRowMatrix₇ r, by rw [show (1 + FirstRowMatrix₇ r) * (1 - FirstRowMatrix₇ r) = 1 - FirstRowMatrix₇ r * FirstRowMatrix₇ r by noncomm_ring, Ar_mul_self_eq_zero, sub_zero],
    by rw [show (1 - FirstRowMatrix₇ r) * (1 + FirstRowMatrix₇ r) = 1 - FirstRowMatrix₇ r * FirstRowMatrix₇ r by noncomm_ring, Ar_mul_self_eq_zero, sub_zero]⟩

theorem V_uni (r : Fin n → F) : Uni (V r) := fun a b hab => by
  show (1 + FirstRowMatrix₇ r) a b = _
  rw [Matrix.add_apply, Matrix.one_apply]
  have : FirstRowMatrix₇ r a b = 0 := by
    by_cases ha : a = 0
    · subst ha; rw [Fin.le_zero_iff.1 hab, Ar_apply_zero_column]
    · simp [FirstRowMatrix₇, ha]
  rw [this, add_zero]

def lj (n j : ℕ) : Fin (n + 1) → ℤ := fun i => if i = 0 then j else 0

def E (π : Fˣ) (j : ℕ) (r : Fin n → F) : GL (Fin (n + 1)) F := V r * dg fun i => π ^ lj n j i

theorem E_0 (π : Fˣ) (j : ℕ) (r : Fin n → F) (a : Fin (n + 1)) : (E π j r).val a 0 = if a = 0 then (π.val ^ j : F) else 0 := by
  rw [E, tri_apply, V_uni r a 0 (Fin.zero_le a)]
  simp [lj]

theorem E_s (π : Fˣ) (j : ℕ) (r : Fin n → F) (a : Fin (n + 1)) (c : Fin n) :
    (E π j r).val a c.succ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) a c.succ + if a = 0 then r c else 0 := by
  rw [E, tri_apply]
  show (1 + FirstRowMatrix₇ r) a c.succ * _ = _
  rw [Matrix.add_apply, Ar_apply_succ_column]
  simp [lj, Fin.succ_ne_zero]

theorem kap (π : Fˣ) (j : ℕ) (r : Fin n → F) (B : GL (Fin (n + 1)) F) (a b : Fin (n + 1)) :
    ((E π j r)⁻¹ * B).val a b =
      (((π ^ lj n j a)⁻¹ : Fˣ) : F) * (B.val a b - if a = 0 then ∑ c, r c * B.val c.succ b else 0) := by
  rw [E, _root_.mul_inv_rev]
  show ((diagonal _ : Matrix (Fin (n + 1)) (Fin (n + 1)) F) * (1 - FirstRowMatrix₇ r) * B.val) a b = _
  rw [mul_assoc, Matrix.diagonal_mul, sub_mul, one_mul, Matrix.sub_apply, Ar_mul_apply]

theorem kap_0 (π : Fˣ) (j : ℕ) (r : Fin n → F) (B : GL (Fin (n + 1)) F) (b : Fin (n + 1)) :
    ‖((E π j r)⁻¹ * B).val 0 b‖ = (‖π.val‖ ^ j)⁻¹ * ‖B.val 0 b - ∑ c, r c * B.val c.succ b‖ := by
  rw [kap, if_pos rfl, norm_mul, Units.val_inv_eq_inv_val, norm_inv, nz]
  simp [lj]

theorem kap_s (π : Fˣ) (j : ℕ) (r : Fin n → F) (B : GL (Fin (n + 1)) F) (a b : Fin (n + 1)) (ha : a ≠ 0) :
    ((E π j r)⁻¹ * B).val a b = B.val a b := by
  rw [kap, if_neg ha]
  simp [lj, ha]

theorem sum_exponentVector_eq (n j : ℕ) : ∑ i, lj n j i = j := by simp [lj]

theorem firstRowRepresentative_bound (π : Fˣ) (hπ : ‖π.val‖ ≤ 1) {δ : ℝ} (h0 : 0 ≤ δ) (j : ℕ) {m : ℕ} (r : Fin (m + 1) → F) (hr : ∀ c, ‖r c‖ ≤ 1) :
    Omg δ (‖π.val‖ ^ j) (E π j r) := by
  refine ⟨fun a b => ?_, fun b => ?_, ?_⟩
  · refine Fin.cases ?_ (fun c => ?_) b
    · rw [E_0]; split_ifs
      · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ
      · simp
    · rw [E_s]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (HasIntegralEntries₆.one _ _) ?_)
      split_ifs
      · exact hr c
      · simp
  · have hl : Fin.last (m + 1) ≠ 0 := (Fin.last_pos).ne'
    rw [Matrix.sub_apply]
    refine Fin.cases ?_ (fun c => ?_) b
    · rw [E_0, if_neg hl, Matrix.one_apply_ne hl]; simpa using h0
    · rw [E_s, if_neg hl]; simpa using h0
  · rw [E, tri_det π (V_uni r), sum_exponentVector_eq, zpow_natCast]

theorem E_inj (π : Fˣ) (j : ℕ) (r r' : Fin n → F) (h : IntegralMatrixGroup ((E π j r)⁻¹ * E π j r')) (c : Fin n) :
    ‖r' c - r c‖ ≤ ‖π.val‖ ^ j := by
  have p0 : 0 < ‖π.val‖ ^ j := pow_pos (norm_pos_iff.2 π.ne_zero) j
  have := h.1 0 c.succ
  rw [kap_0, E_s, if_pos rfl, Matrix.one_apply_ne (Fin.succ_ne_zero c).symm, zero_add] at this
  have e : ∑ d, r d * (E π j r').val d.succ c.succ = r c := by
    simp only [E_s, Fin.succ_ne_zero, if_false, add_zero, Matrix.one_apply, Fin.succ_inj]
    simp
  rw [e, inv_mul_le_iff₀ p0, mul_one] at this
  exact this

theorem E_00 (π : Fˣ) (j : ℕ) (r : Fin n → F) {y : GL (Fin (n + 1)) F} (hy : Uni y) (t : Fin (n + 1) → Fˣ)
    (h : IntegralMatrixGroup ((E π j r)⁻¹ * (y * dg t))) : ‖(y * dg t).val 0 0‖ = ‖π.val‖ ^ j := by
  have p0 : 0 < ‖π.val‖ ^ j := pow_pos (norm_pos_iff.2 π.ne_zero) j
  have c0 : ∀ c : Fin n, (y * dg t).val c.succ 0 = 0 := fun c => by
    rw [tri_apply, hy _ _ (Fin.zero_le _), if_neg (Fin.succ_ne_zero c), zero_mul]
  have k0 : ∀ c : Fin n, ((E π j r)⁻¹ * (y * dg t)).val c.succ 0 = 0 := fun c => by
    rw [kap_s _ _ _ _ _ _ (Fin.succ_ne_zero c), c0]
  have e1 := congrFun (congrFun ((E π j r)⁻¹ * (y * dg t)).inv_val 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply_eq] at e1
  simp only [k0, mul_zero, Finset.sum_const_zero, add_zero] at e1
  have n1 : ‖((E π j r)⁻¹ * (y * dg t)).val 0 0‖ = 1 := by
    refine le_antisymm (h.1 0 0) ?_
    have := congrArg norm e1
    rw [norm_mul, norm_one] at this
    calc (1 : ℝ) = _ := this.symm
      _ ≤ 1 * ‖((E π j r)⁻¹ * (y * dg t)).val 0 0‖ := mul_le_mul_of_nonneg_right (h.2 0 0) (norm_nonneg _)
      _ = _ := one_mul _
  rw [kap_0] at n1
  simp only [c0, mul_zero, Finset.sum_const_zero, sub_zero] at n1
  field_simp at n1
  exact n1

end GeneralLinearForms.Proofs₂.HermiteNormalFormExistence
