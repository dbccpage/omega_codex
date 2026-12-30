import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.WhittakerFunctional.LowerTriangular
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.WhittakerFunctionalInduction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {n : ℕ}

theorem comp_mul_right_mem_smoothRealPrincipalSeries (hr1 : St_r1) (c : ℕ → ℕ × ℂ) (f : GL (Fin n) ℝ → ℂ) (hf : f ∈ SmoothRealPrincipalSeries n c) (g : GL (Fin n) ℝ) :
    (fun x => f (x * g)) ∈ SmoothRealPrincipalSeries n c := by
  refine ⟨fun y t h hy => ?_, (hr1 n f hf.2).2.1 g⟩
  show f (y * dg t * h * g) = _ * f (h * g)
  rw [mul_assoc (y * dg t) h g]; exact hf.1 y t (h * g) hy

theorem T_at {l : ℕ} {V : Set (GL (Fin n) ℝ → ℂ)} {T : (GL (Fin n) ℝ → ℂ) → GL (Fin n) ℝ → ℂ} (I : Inv V l T)
    (f : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) : T f g = T (fun x => f (x * g)) 1 := by
  rw [I.rt f g 1, one_mul]

theorem zs_of_zs_succ (l : ℕ) (z : GL (Fin n) ℝ) (h : IsUnipotentTrivialColumns₂ (l + 1) z) : IsUnipotentTrivialColumns₂ l z :=
  ⟨h.1, fun a b hb hab => h.2 a b (by omega) hab⟩

theorem zs_mul_col (hm : St_mat) (l : ℕ) (z : GL (Fin n) ℝ) (h : IsUnipotentTrivialColumns₂ (l + 1) z) (x : Fin l → ℝ) :
    IsUnipotentTrivialColumns₂ l (z * col l x) :=
  ((hm ℝ n).zs l).2.1 _ _ (zs_of_zs_succ l z h) ((hm ℝ n).col l x 0).1

theorem mul_col_apply_of_zs (l : ℕ) (hl : l < n) (z : GL (Fin n) ℝ) (h : IsUnipotentTrivialColumns₂ (l + 1) z) (x : Fin l → ℝ) (a : Fin n) (ha : a.val < l) :
    (z * col l x).val a ⟨l, hl⟩ = x ⟨a, ha⟩ := by
  rw [Units.val_mul, GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.mul_col, if_pos rfl]
  have h0 : z.val a ⟨l, hl⟩ = 0 := h.2 a _ (by show l < l + 1; omega) (fun e => by rw [e] at ha; simp at ha)
  rw [h0, zero_add, Finset.sum_eq_single a]
  · rw [dif_pos ha]
    have : z.val a a = 1 := by rw [h.1 a a le_rfl, if_pos rfl]
    rw [this, one_mul]
  · intro b _ hb
    split_ifs with hb'
    · rw [h.2 a b (by omega) (Ne.symm hb), zero_mul]
    · rfl
  · simp

theorem bn_of_bn_mul_col {l : ℕ} (z : GL (Fin n) ℝ) (x : Fin l → ℝ) (R : ℝ) (hR : HasEntriesBoundedBy R (z * col l x)) :
    HasEntriesBoundedBy (n * (max R 0 * (1 + ‖x‖))) z := by
  have e1 : z = (z * col l x) * col l (-x) := by
    rw [← GeneralLinearForms.Proofs₂.MatrixMapContinuity.col_inv, mul_inv_cancel_right]
  have e2 : z⁻¹ = col l x * (z * col l x)⁻¹ := by
    rw [_root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  intro a b
  constructor
  · rw [e1, Units.val_mul]
    refine GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.norm_mul_apply_le_of_norm_apply_le _ _ (max R 0) (1 + ‖x‖) hR0 (fun a b => (hR a b).1.trans (le_max_left _ _)) ?_ a b
    intro a b; have := GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.col_le (n := n) (-x) a b; rwa [norm_neg] at this
  · have : z.inv = (z⁻¹ : GL (Fin n) ℝ).val := rfl
    rw [this, e2, Units.val_mul]
    have h2 := GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.norm_mul_apply_le_of_norm_apply_le (col l x : GL (Fin n) ℝ).val ((z * col l x)⁻¹ : GL (Fin n) ℝ).val (1 + ‖x‖) (max R 0)
      (by positivity) (fun a b => GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.col_le x a b) (fun a b => (hR a b).2.trans (le_max_left _ _)) a b
    rwa [mul_comm (1 + ‖x‖)] at h2

theorem cl_col (hm : St_mat) (l : ℕ) (f : GL (Fin n) ℝ → ℂ) (h : HasBoundedCellSupport l f) (x : Fin l → ℝ) :
    HasBoundedCellSupport (l + 1) (fun y => f (y * col l x)) := by
  obtain ⟨R, hR⟩ := h
  refine ⟨n * (max R 0 * (1 + ‖x‖)), fun z hz hne => ?_⟩
  have hb := hR (z * col l x) (zs_mul_col hm l z hz x) (by simpa [mul_assoc] using hne)
  exact bn_of_bn_mul_col z x R hb

end
end GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
