import Gln.AutomorphicForms.GeneralLinear.MatrixZetaIntegrals.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.RightHalfPlaneUnitBall
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals

section pure
variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}

def OO (K : Type) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    show ‖a * b‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by show ‖(1 : K)‖ ≤ 1; simp
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by show ‖(0 : K)‖ ≤ 1; simp
  neg_mem' := fun {a} ha => by show ‖-a‖ ≤ 1; rw [norm_neg]; exact ha

theorem det_le (M : Matrix (Fin n) (Fin n) K) (h : ∀ a b, ‖M a b‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  let M' : Matrix (Fin n) (Fin n) (OO K) := Matrix.of fun a b => ⟨M a b, h a b⟩
  have e : M = (OO K).subtype.mapMatrix M' := by ext a b; rfl
  rw [e, ← RingHom.map_det]
  exact (M'.det).2

theorem sum_le {ι : Type} (s : Finset ι) (f : ι → K) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) : ‖∑ i ∈ s, f i‖ ≤ c :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc h

theorem det_cong (r : K) (hr0 : r ≠ 0) (hr : ‖r‖ ≤ 1) (Y : Matrix (Fin n) (Fin n) K) (h : ∀ a b, ‖(Y - 1) a b‖ ≤ ‖r‖) :
    ‖Y.det - 1 - (Y - 1).trace‖ ≤ ‖r‖ ^ 2 := by
  have hp : 0 < ‖r‖ := norm_pos_iff.2 hr0
  let M' : Matrix (Fin n) (Fin n) (OO K) := Matrix.of fun a b => ⟨r⁻¹ * (Y - 1) a b, by
    show ‖r⁻¹ * (Y - 1) a b‖ ≤ 1
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hp, mul_one]; exact h a b⟩
  let r' : OO K := ⟨r, hr⟩
  have e0 : (OO K).subtype.mapMatrix M' = r⁻¹ • (Y - 1) := by ext a b; rfl
  have e : Y = (OO K).subtype.mapMatrix (1 + r' • M') := by
    rw [map_add, map_one]
    have : (OO K).subtype.mapMatrix (r' • M') = r • (OO K).subtype.mapMatrix M' := by ext a b; rfl
    rw [this, e0, smul_smul, mul_inv_cancel₀ hr0, one_smul]; abel
  have key := congrArg (OO K).subtype (Matrix.det_one_add_smul r' M')
  rw [RingHom.map_det, ← e] at key
  set E := (Matrix.det (1 + (Polynomial.X : Polynomial (OO K)) • M'.map Polynomial.C)).divX.divX.eval r' with hE
  have t : (OO K).subtype (Matrix.trace M') = r⁻¹ * (Y - 1).trace := by
    rw [Matrix.trace, Matrix.trace, map_sum, Finset.mul_sum]; rfl
  rw [map_add, map_add, map_one, map_mul, map_mul, map_pow, t] at key
  have r1 : (OO K).subtype r' = r := rfl
  rw [r1] at key
  have : Y.det - 1 - (Y - 1).trace = (OO K).subtype E * r ^ 2 := by
    rw [key]; field_simp; ring
  rw [this, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) E.2

theorem norm_det_sub_one_le (r : K) (hr0 : r ≠ 0) (hr : ‖r‖ ≤ 1) (Y : Matrix (Fin n) (Fin n) K) (h : ∀ a b, ‖(Y - 1) a b‖ ≤ ‖r‖) :
    ‖Y.det - 1‖ ≤ ‖r‖ := by
  have h1 := det_cong r hr0 hr Y h
  have h2 : ‖(Y - 1).trace‖ ≤ ‖r‖ := sum_le _ _ _ (norm_nonneg _) fun i _ => h i i
  have h3 : ‖r‖ ^ 2 ≤ ‖r‖ := by nlinarith [norm_nonneg r]
  have : Y.det - 1 = (Y.det - 1 - (Y - 1).trace) + (Y - 1).trace := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans h3) h2)

theorem ent_le1 (r : K) (hr : ‖r‖ ≤ 1) (Y : Matrix (Fin n) (Fin n) K) (h : ∀ a b, ‖(Y - 1) a b‖ ≤ ‖r‖) (a b : Fin n) : ‖Y a b‖ ≤ 1 := by
  have : Y a b = (Y - 1) a b + (1 : Matrix (Fin n) (Fin n) K) a b := by simp
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((h a b).trans hr) ?_)
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem inv_le1 (r : K) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (y : GL (Fin n) K) (h : ∀ a b, ‖(y.val - 1) a b‖ ≤ ‖r‖) (a b : Fin n) :
    ‖y.inv a b‖ ≤ 1 := by
  have h1 := norm_det_sub_one_le r hr0 hr.le y.val h
  have hd : ‖y.val.det‖ = 1 := by
    have e : y.val.det = (y.val.det - 1) + 1 := by ring
    have hlt : ‖y.val.det - 1‖ < ‖(1 : K)‖ := by rw [norm_one]; exact h1.trans_lt hr
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le, norm_one]
  have e : y.inv = y.val⁻¹ := by
    have : y.inv = (y⁻¹).val := rfl
    rw [this, Matrix.coe_units_inv]
  rw [e, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv, hd, inv_one, one_mul,
    Matrix.adjugate_apply]
  refine det_le _ fun c d => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact ent_le1 r hr.le _ h c d
end pure

end GeneralLinearForms.Proofs₂.RightHalfPlaneUnitBall
