import Gln.GaussianModel.FiniteCovers.CuspForms.Classical.RamanujanRoots

noncomputable section
namespace FiniteCoverTheory.Rational
open ModularForm (eta)
open ModularGroup (S T)
open ZMod (stdAddChar)
open scoped MatrixGroups

def etaSqMultiplierExp (a b c d : ZMod 12) : ZMod 12 := (1 - c * c) * (b * d + 3 * (c - 1) * d + c + 3) + c * (a + d - 3)

theorem etaSqMultiplierExp_step : ∀ a b c d : ZMod 12, a * d - b * c = 1 →
    etaSqMultiplierExp b (-a) d (-c) = etaSqMultiplierExp a b c d + -3 ∧ etaSqMultiplierExp a (a + b) c (c + d) = etaSqMultiplierExp a b c d + 1 := by decide +kernel

def multiplier (A : Matrix (Fin 2) (Fin 2) (ZMod 12)) : ℂ := stdAddChar (etaSqMultiplierExp (A 0 0) (A 0 1) (A 1 0) (A 1 1))

theorem multiplier_one : multiplier 1 = 1 := by simp [multiplier, etaSqMultiplierExp]

theorem eta_step {s} (m : s ∈ ({S, T} : Set SL(2, ℤ))) : ∃ c ≠ 0, (∀ γ : SL(2, ℤ), multiplier (reduce 12 (γ * s).1) = multiplier (reduce 12 γ) * c) ∧
    ∀ z : ℂ, 0 < z.im → turn 1 (eta · ^ 2) (toReal s) z = c * eta z ^ 2 := by
  have k (γ : SL(2, ℤ)) := etaSqMultiplierExp_step (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) ((Matrix.det_fin_two _).symm.trans (det_reduce (M := 12) γ) :)
  obtain rfl | rfl := m
  · refine ⟨stdAddChar ((-3 : ℤ) : ZMod 12), Circle.coe_ne_zero _, fun γ => ?_, fun z y => ?_⟩
    · simp [multiplier, Matrix.mul_apply, k, AddChar.map_add_eq_mul]
    have e := ModularForm.eta_comp_eq_csqrt_I_inv y
    have n : z ≠ 0 := by rintro rfl; simp at y
    have q (z : ℂ) : z.sqrt ^ 2 = z := by simp [Complex.sqrt]
    rw [ZMod.stdAddChar_coe, show 2 * Real.pi * Complex.I * (-3 : ℤ) / (12 : ℕ) = -Real.pi / 2 * Complex.I by push_cast; ring]
    simp at e; simp [turn, act, den, e, mul_pow, q]; field_simp
  · refine ⟨stdAddChar ((1 : ℤ) : ZMod 12), Circle.coe_ne_zero _, fun γ => ?_, fun z y => ?_⟩
    · simp [multiplier, Matrix.mul_apply, k, AddChar.map_add_eq_mul]
    have q : Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z := by simp [Function.Periodic.qParam, mul_add, Complex.exp_add]
    rw [ZMod.stdAddChar_coe]; simp [turn, act, den, eta, ModularForm.eta_q, q, mul_pow, ← mul_assoc]
    left; simp only [Function.Periodic.qParam, sq, ← Complex.exp_add]; congr 1; push_cast; ring

theorem eta_modular (γ : SL(2, ℤ)) : ∀ z : ℂ, 0 < z.im → turn 1 (eta · ^ 2) (toReal γ) z = multiplier (reduce 12 γ) * eta z ^ 2 := by
  have mul {γ : SL(2, ℤ)} {c} (h : ∀ z : ℂ, 0 < z.im → turn 1 (eta · ^ 2) (toReal γ) z = c * eta z ^ 2) (s : SL(2, ℤ)) {z : ℂ} (y : 0 < z.im) :
      turn 1 (eta · ^ 2) (toReal (γ * s).1) z = c * turn 1 (eta · ^ 2) (toReal s) z := by
    rw [γ.coe_mul, map_mul, turn_mul (by simp) y, turn, h _ (act_pos (by simp) y), mul_assoc]; rfl
  suffices ∃ c ≠ 0, (∀ δ : SL(2, ℤ), multiplier (reduce 12 (δ * γ).1) = multiplier (reduce 12 δ) * c) ∧
      ∀ z : ℂ, 0 < z.im → turn 1 (eta · ^ 2) (toReal γ) z = c * eta z ^ 2 by
    obtain ⟨c, -, a, b⟩ := this
    rwa [← one_mul γ, a, Matrix.SpecialLinearGroup.coe_one, map_one, multiplier_one, one_mul, one_mul]
  refine Subgroup.closure_induction (fun _ => eta_step) ⟨1, by simp [turn, act, den]⟩ ?_ ?_ (SpecialLinearGroup.SL2Z_generators.ge (Subgroup.mem_top γ))
  · rintro s t - - ⟨c, m, a, b⟩ ⟨d, n, p, q⟩
    exact ⟨_, mul_ne_zero m n, fun δ => by rw [← mul_assoc, p, a, mul_assoc], fun z y => by rw [mul b _ y, q _ y, mul_assoc]⟩
  · rintro s - ⟨c, n, a, b⟩
    refine ⟨_, inv_ne_zero n, fun δ => by rw [eq_mul_inv_iff_mul_eq₀ n, ← a, inv_mul_cancel_right], fun z y => ?_⟩
    rw [eq_inv_mul_iff_mul_eq₀ n, ← mul b _ y]; simp [turn, act, den]

def etaChar : DirichletCharacter ℂ 12 := MulChar.ringHomComp (R' := ℤ)
  { toFun d := if d = 1 ∨ d = 5 then 1 else if d = 7 ∨ d = 11 then -1 else 0, map_one' := rfl, map_mul' := by decide, map_nonunit' := by decide }
  (Int.castRingHom ℂ)

theorem isRoot_eta : IsRoot 1 (eta · ^ 2) etaChar multiplier where
  weight := rfl
  analytic y := (DifferentiableOn.analyticAt (fun _ m => (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet m).differentiableWithinAt)
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds y)).pow 2
  power _ := (pow_mul ..).symm
  modular := eta_modular
  order _ := by rw [multiplier, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
  diagonal {A} b c e := by
    have six : stdAddChar ((6 : ℤ) : ZMod 12) = -1 := by rw [ZMod.stdAddChar_coe, ← Complex.exp_pi_mul_I]; congr 1; push_cast; ring
    have : ∀ a d : ZMod 12, a * d - 0 * 0 = 1 →
      (d = 1 ∨ d = 5) ∧ etaSqMultiplierExp a 0 0 d = 0 ∨ ¬(d = 1 ∨ d = 5) ∧ (d = 7 ∨ d = 11) ∧ etaSqMultiplierExp a 0 0 d = (6 : ℤ) := by decide
    rw [Matrix.det_fin_two, b, c] at e
    change _ = ((ite _ _ _ : ℤ) : ℂ)
    obtain h | h := this _ _ e <;> simp only [multiplier, b, c, h, six] <;> simp

theorem isRoot_delta : IsRoot 12 (eta · ^ 24) (1 : DirichletCharacter ℂ 1) 1 where
  weight := rfl
  analytic y := by simpa only [← pow_mul] using (isRoot_eta.analytic y).fun_pow 12
  power _ := pow_one _
  modular γ z y := (turn_slash γ ⟨z, y⟩).trans ((congrFun (CuspForm.discriminant.slash_action_eq' _ ⟨γ, rfl⟩) ⟨z, y⟩).trans (one_mul _).symm)
  order _ := one_pow _
  diagonal _ _ _ := (MulChar.one_apply (isUnit_of_subsingleton _)).symm

end FiniteCoverTheory.Rational
