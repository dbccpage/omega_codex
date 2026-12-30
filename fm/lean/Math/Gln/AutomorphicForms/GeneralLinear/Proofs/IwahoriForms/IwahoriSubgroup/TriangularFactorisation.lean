import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.IwahoriSubgroup.EliminationMatrices

open Matrix RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriFactorisation₃
open GeneralLinearForms.Proofs₂.TypeSubgroup GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}

theorem step {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (e : Fin n) {M : Matrix (Fin n) (Fin n) K} (h : Inv ρ (e.val + 1) M) :
    ∃ x r : Fin n → K, (∀ a, ‖x a‖ ≤ 1) ∧ (∀ b, ‖r b‖ ≤ ρ) ∧ Inv ρ e.val ((ux e x).inv * M * (ux e r).invᵀ) := by
  have hu : ‖M e e‖ = 1 := h.dn e
  have hu0 : M e e ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; norm_num)
  refine ⟨fun a => M a e / M e e, fun b => if b < e then M e b / M e e else 0,
    fun a => by rw [norm_div, hu, div_one]; exact h.ig _ _, fun b => ?_, ?_⟩
  · dsimp only
    split_ifs with hb
    · rw [norm_div, hu, div_one]; exact h.lo _ _ hb
    · simpa using h0
  have F : ∀ a b, ((ux e fun a => M a e / M e e).inv * M * (ux e fun b => if b < e then M e b / M e e else 0).invᵀ) a b =
      M a b - (if a < e ∨ b < e then M a e * M e b / M e e else 0) := by
    intro a b
    rw [ent]
    by_cases ha : a < e <;> by_cases hb : b < e <;> simp [ha, hb] <;> field_simp <;> ring
  have nT : ∀ a b, ‖M a e * M e b / M e e‖ = ‖M a e‖ * ‖M e b‖ := fun a b => by rw [norm_div, hu, div_one, norm_mul]
  have big : ∀ a b : Fin n, a ≠ b → (e < a ∨ e < b) → M a b = 0 := fun a b hab hh =>
    h.zr a b hab (hh.imp (fun x => x) (fun x => x))
  refine ⟨fun a b => ?_, fun a b hab => ?_, fun a => ?_, fun a b hab hh => ?_⟩
  · rw [F]
    refine norm_sub_le_of_le_ultrametric₃ (h.ig a b) ?_
    split_ifs
    · rw [nT]; exact mul_le_one₀ (h.ig _ _) (norm_nonneg _) (h.ig _ _)
    · simp
  · rw [F]
    refine norm_sub_le_of_le_ultrametric₃ (h.lo a b hab) ?_
    split_ifs
    · rw [nT]
      rcases lt_or_ge e a with he | he
      · exact (mul_le_of_le_one_right (norm_nonneg _) (h.ig _ _)).trans (h.lo _ _ he)
      · exact (mul_le_of_le_one_left (norm_nonneg _) (h.ig _ _)).trans (h.lo _ _ (lt_of_lt_of_le hab he))
    · simpa using h0
  · rw [F]
    split_ifs with ha
    · refine norm_eq_one (y := M a a) ?_ (h.dn a)
      rw [sub_sub_cancel_left, norm_neg, nT]
      have ha' : a < e := ha.elim id id
      exact lt_of_le_of_lt ((mul_le_of_le_one_left (norm_nonneg _) (h.ig _ _)).trans (h.lo _ _ ha')) h1
    · rw [sub_zero]; exact h.dn a
  · rw [F]
    have hh' : e ≤ a ∨ e ≤ b := hh
    rcases lt_trichotomy a e with ha | ha | ha
    · have hb : e ≤ b := hh'.resolve_left (not_le.2 ha)
      rcases hb.lt_or_eq with hb | hb
      · rw [big a b hab (Or.inr hb), big e b (ne_of_lt hb) (Or.inr hb)]; simp
      · subst hb; rw [if_pos (Or.inl ha)]; field_simp; ring
    · subst ha
      rcases lt_or_ge b a with hb | hb
      · rw [if_pos (Or.inr hb)]; field_simp; ring
      · have hb' : a < b := lt_of_le_of_ne hb hab
        rw [big a b hab (Or.inr hb')]; simp
    · rw [big a b hab (Or.inl ha), big a e (ne_of_gt ha) (Or.inl ha)]; simp

def IsIntegralUpperUnipotent₂ (y : GL (Fin n) K) : Prop := IsIntegralMatrix₁₄ y.val ∧ IsIntegralMatrix₁₄ y.inv ∧ Uni y
def IsIntegralLowerUnipotent (ρ : ℝ) (l : GL (Fin n) K) : Prop := IsIntegralMatrix₁₄ l.val ∧ IsIntegralMatrix₁₄ l.inv ∧ Uni (transposeInverse₃ l) ∧ Lo ρ l.val

theorem uni_ux_and_inv (e : Fin n) (x : Fin n → K) : Uni (ux e x) ∧ Uni (ux e x)⁻¹ := by
  constructor
  · intro a b hab
    rw [eliminationUnit_val, Matrix.add_apply, E_low e x hab, add_zero, one_apply]
  · intro a b hab
    show (ux e x).inv a b = _
    rw [ux_inv_eq_one_sub, Matrix.sub_apply, E_low e x hab, sub_zero, one_apply]

theorem Ig_ux_and_inv {e : Fin n} {x : Fin n → K} (h : ∀ a, ‖x a‖ ≤ 1) : IsIntegralMatrix₁₄ (ux e x).val ∧ IsIntegralMatrix₁₄ (ux e x).inv := by
  constructor
  · intro a b; rw [eliminationUnit_val]; exact norm_add_le_of_le_ultrametric₆ (isIntegralMatrix_one₄ a b) (norm_eliminationMatrix_entry_le zero_le_one h a b)
  · intro a b; rw [ux_inv_eq_one_sub]; exact norm_sub_le_of_le_ultrametric₃ (isIntegralMatrix_one₄ a b) (norm_eliminationMatrix_entry_le zero_le_one h a b)

theorem fac (hU : ∀ g h : GL (Fin n) K, Uni g → Uni h → Uni (g * h)) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∀ p ≤ n, ∀ M : Matrix (Fin n) (Fin n) K, Inv ρ p M → ∃ (y l : GL (Fin n) K) (d : Fin n → K), IsIntegralUpperUnipotent₂ y ∧ IsIntegralLowerUnipotent ρ l ∧
      (∀ i, ‖d i‖ = 1) ∧ M = y.val * diagonal d * l.val := by
  intro p
  induction p with
  | zero =>
    intro _ M h
    have u1 : Uni (1 : GL (Fin n) K) := fun a b _ => by rw [Units.val_one, one_apply]
    refine ⟨1, 1, fun i => M i i, ⟨isIntegralMatrix_one₄, isIntegralMatrix_one₄, u1⟩, ⟨isIntegralMatrix_one₄, isIntegralMatrix_one₄, ?_, ?_⟩, h.dn, ?_⟩
    · have : transposeInverse₃ (1 : GL (Fin n) K) = 1 := Units.ext transpose_one
      rw [this]; exact u1
    · intro a b hab
      rw [Units.val_one, one_apply_ne (ne_of_gt hab)]; simpa using h0
    · rw [Units.val_one, one_mul, mul_one]
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · rw [diagonal_apply_ne _ hab, h.zr a b hab (Or.inl (Nat.zero_le _))]
  | succ p ih =>
    intro hp M h
    obtain ⟨x, r, hx, hr, h'⟩ := step h0 h1 ⟨p, hp⟩ h
    obtain ⟨y, l, d, hy, hl, hd, e⟩ := ih (by omega) _ h'
    set X := ux (⟨p, hp⟩ : Fin n) x
    set R := ux (⟨p, hp⟩ : Fin n) r
    have hr1 : ∀ b, ‖r b‖ ≤ 1 := fun b => (hr b).trans h1.le
    refine ⟨X * y, l * transposeInverse₃ R⁻¹, d, ⟨isIntegralMatrix_mul (Ig_ux_and_inv hx).1 hy.1, isIntegralMatrix_mul hy.2.1 (Ig_ux_and_inv hx).2, hU _ _ (uni_ux_and_inv _ _).1 hy.2.2⟩,
      ⟨isIntegralMatrix_mul hl.1 fun a b => (Ig_ux_and_inv hr1).1 b a, isIntegralMatrix_mul (fun a b => (Ig_ux_and_inv hr1).2 b a) hl.2.1, ?_, ?_⟩, hd, ?_⟩
    · have : transposeInverse₃ (l * transposeInverse₃ R⁻¹) = transposeInverse₃ l * R⁻¹ := Units.ext (by
        show (l * transposeInverse₃ R⁻¹).invᵀ = l.invᵀ * R.inv
        show ((transposeInverse₃ R⁻¹).inv * l.inv)ᵀ = _
        rw [transpose_mul]
        rfl)
      rw [this]; exact hU _ _ hl.2.2.1 (uni_ux_and_inv _ _).2
    · refine lo_mul h0 hl.1 hl.2.2.2 (fun a b => (Ig_ux_and_inv hr1).1 b a) fun a b hab => ?_
      show ‖R.val b a‖ ≤ ρ
      rw [eliminationUnit_val, Matrix.add_apply, one_apply_ne (ne_of_lt hab), zero_add]
      exact norm_eliminationMatrix_entry_le h0 hr b a
    · show M = X.val * y.val * diagonal d * (l.val * R.valᵀ)
      have e2 : X.val * y.val * diagonal d * (l.val * R.valᵀ) = X.val * (y.val * diagonal d * l.val) * R.valᵀ := by
        simp only [Matrix.mul_assoc]
      rw [e2, ← e]
      have e3 : X.val * (X.inv * M * R.invᵀ) * R.valᵀ = (X.val * X.inv) * M * (R.invᵀ * R.valᵀ) := by
        simp only [Matrix.mul_assoc]
      rw [e3, X.val_inv, ← transpose_mul, R.val_inv, transpose_one, one_mul, mul_one]

end GeneralLinearForms.Proofs₂.IwahoriFactorisation₃
