import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.UnipotentCoordinates.FirstRowMatrices

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CellWordDerivatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem hasDerivAt_matrix_of_entries₂ {m : ℕ} {z : ℝ → Matrix (Fin m) (Fin m) 𝕜} {Y : Matrix (Fin m) (Fin m) 𝕜} {s : ℝ}
    (h : ∀ a b, HasDerivAt (fun u => z u a b) (Y a b) s) : HasDerivAt z Y s :=
  hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => h a b

theorem curve (k1c : ChainRuleAlongCurve) {m : ℕ} {F : GL (Fin m) 𝕜 → ℂ} (hF : Sm F) (g1 g2 : GL (Fin m) 𝕜) (E : ℝ → GL (Fin m) 𝕜)
    (Z : Matrix (Fin m) (Fin m) 𝕜) (h0 : E 0 = 1) (hE : ∀ a b, HasDerivAt (fun u => (E u).val a b) (Z a b) 0) :
    HasDerivAt (fun u => F (g1 * E u * g2)) (li (g2⁻¹.val * Z * g2.val) F (g1 * g2)) 0 := by
  have h := k1c 𝕜 m F hF (fun u => g1 * E u * g2) (g1.val * Z * g2.val) 0 (hasDerivAt_matrix_of_entries₂ fun a b => by
    simp only [Units.val_mul, Matrix.mul_apply, Finset.sum_mul]
    refine HasDerivAt.fun_sum fun c _ => HasDerivAt.fun_sum fun d _ => ?_
    exact ((hE d c).const_mul _).mul_const _)
  simp only [h0, mul_one] at h
  have e : (g1 * g2)⁻¹.val * (g1.val * Z * g2.val) = g2⁻¹.val * Z * g2.val := by
    rw [_root_.mul_inv_rev, Units.val_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc g1⁻¹.val g1.val, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  rw [e] at h; exact h

theorem lieDeriv_add_left (k1b : LieDerivativeRules) {m : ℕ} {F : GL (Fin m) 𝕜 → ℂ} (hF : Sm F) (X Y : Matrix (Fin m) (Fin m) 𝕜) :
    li (X + Y) F = li X F + li Y F := by
  have := (k1b 𝕜 m F F hF hF X).1 Y 1
  simpa using this

theorem lieDeriv_zero_left (k1b : LieDerivativeRules) {m : ℕ} {F : GL (Fin m) 𝕜 → ℂ} (hF : Sm F) : li (0 : Matrix (Fin m) (Fin m) 𝕜) F = 0 := by
  have := lieDeriv_add_left k1b hF 0 0
  rw [add_zero] at this
  exact left_eq_add.1 this

theorem lieDeriv_smul_left (k1b : LieDerivativeRules) {m : ℕ} {F : GL (Fin m) 𝕜 → ℂ} (hF : Sm F) (r : ℝ) (X : Matrix (Fin m) (Fin m) 𝕜) :
    li (r • X) F = (r : ℂ) • li X F := by
  have := (k1b 𝕜 m F F hF hF X).1 0 r
  rw [add_zero, lieDeriv_zero_left k1b hF, add_zero] at this
  exact this

theorem lieDeriv_sum_smul_left (k1b : LieDerivativeRules) {m : ℕ} {F : GL (Fin m) 𝕜 → ℂ} (hF : Sm F) {ι : Type} (s : Finset ι) (r : ι → ℝ) (X : ι → Matrix (Fin m) (Fin m) 𝕜) :
    li (∑ i ∈ s, r i • X i) F = ∑ i ∈ s, (r i : ℂ) • li (X i) F := by
  induction s using Finset.induction_on with
  | empty => simpa using lieDeriv_zero_left k1b hF
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lieDeriv_add_left k1b hF, lieDeriv_smul_left k1b hF, ih]

def cf {m : ℕ} (q : Fin m × Fin m × Bool) (A : Matrix (Fin m) (Fin m) 𝕜) : ℝ := if q.2.2 then RCLike.im (A q.1 q.2.1) else RCLike.re (A q.1 q.2.1)

theorem mat_exp {m : ℕ} (A : Matrix (Fin m) (Fin m) 𝕜) :
    A = ∑ q : Fin m × Fin m × Bool, cf q A • single q.1 q.2.1 (if q.2.2 then (RCLike.I : 𝕜) else 1) := by
  ext a b
  rw [Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single a, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · simp [cf, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
    rw [add_comm]; exact (RCLike.re_add_im _).symm
  · intro c _ hc; simp [Matrix.smul_apply, hc]
  · simp
  · intro c _ hc; simp [Matrix.smul_apply, hc]
  · simp

theorem li_eq_sum_cf_smul_fld (k1b : LieDerivativeRules) {m : ℕ} {F : GL (Fin m) 𝕜 → ℂ} (hF : Sm F) (A : Matrix (Fin m) (Fin m) 𝕜) :
    li A F = ∑ q : Fin m × Fin m × Bool, (cf q A : ℂ) • fld q F := by
  conv_lhs => rw [mat_exp A]
  exact lieDeriv_sum_smul_left k1b hF _ _ _

end GeneralLinearForms.Proofs₂.CellWordDerivatives
