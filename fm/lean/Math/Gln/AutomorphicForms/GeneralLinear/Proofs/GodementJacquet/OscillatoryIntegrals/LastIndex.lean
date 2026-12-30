import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RealPrincipalSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.BlockEmbedding
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Continuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OscillatoryIntegralDerivative
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.MatrixBlockEmbedding (up_entry up_up up_col col_entry)
open GeneralLinearForms.Proofs₂.MatrixMapContinuity (cont_col cont_up)

variable {n l : ℕ}

def la (hl : 0 < l) : Fin l := ⟨l - 1, by omega⟩

theorem val_add_one_eq_iff_eq_la (hl : 0 < l) (a : Fin l) : a.val + 1 = l ↔ a = la hl := by
  rw [Fin.ext_iff]; show _ ↔ a.val = l - 1; omega

theorem det_rw (hl : 0 < l) (ξ : Fin l → ℝ) : (rwM l l ξ).det = ξ (la hl) := by
  rw [det_of_isLowerTriangular]
  · rw [Finset.prod_eq_single (la hl)]
    · simp [rwM, la, Nat.sub_add_cancel hl]
    · intro b _ hb
      have : ¬ b.val + 1 = l := fun h => hb ((val_add_one_eq_iff_eq_la hl b).1 h)
      simp [rwM, this]
    · simp
  · intro i j hij
    have hij' : i < j := hij
    simp only [rwM, of_apply]
    split_ifs with h1 h2 h3
    · exfalso; have := j.2; have : i.val < j.val := hij'; omega
    · rfl
    · exact absurd h3 hij'.ne
    · rfl

def ga (hl : 0 < l) (ξ : Fin l → ℝ) (h : ξ (la hl) ≠ 0) : GL (Fin l) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero (rwM l l ξ) (by rw [det_rw hl]; exact h)

theorem ga_val_eq_rwM (hl : 0 < l) (ξ : Fin l → ℝ) (h : ξ (la hl) ≠ 0) : (ga hl ξ h).val = rwM l l ξ := rfl

theorem gam_eq (hl : 0 < l) (hn : l ≤ n) (ξ : Fin l → ℝ) (h : ξ (la hl) ≠ 0) : gam n l ξ = up hn (ga hl ξ h) := by
  have e : rwM n l ξ = (up hn (ga hl ξ h)).val := by
    ext i j
    rw [up_entry, ga_val_eq_rwM]
    simp only [rwM, of_apply]
    split_ifs <;> first | rfl | (exfalso; simp_all [Fin.ext_iff]; done) | (exfalso; omega)
  have hu : IsUnit (rwM n l ξ) := e ▸ (up hn (ga hl ξ h)).isUnit
  unfold gam
  rw [dif_pos hu]
  exact Units.ext (hu.unit_spec.trans e)

def cl (hl : 0 < l) (ξ : Fin l → ℝ) : Fin l → ℝ := Function.update ξ (la hl) (max (ξ (la hl)) (1 / 2))

theorem cl_pos (hl : 0 < l) (ξ : Fin l → ℝ) : cl hl ξ (la hl) ≠ 0 := by
  unfold cl
  rw [Function.update_self]
  have : (1 / 2 : ℝ) ≤ max (ξ (la hl)) (1 / 2) := le_max_right _ _
  intro h; rw [h] at this; norm_num at this

theorem cl_cont (hl : 0 < l) : Continuous (cl hl) := by
  unfold cl
  exact continuous_id.update _ ((continuous_apply _).max continuous_const)

theorem cl_eq (hl : 0 < l) {F : (Fin l → ℝ) → ℂ} (hF : Bump l F) {ξ : Fin l → ℝ} (h : F ξ ≠ 0) : cl hl ξ = ξ := by
  have h1 := (norm_le_pi_norm _ (la hl)).trans (hF.2 ξ h)
  rw [Pi.sub_apply, if_pos ((val_add_one_eq_iff_eq_la hl _).2 rfl), Real.norm_eq_abs, abs_le] at h1
  unfold cl
  rw [max_eq_left (by linarith [h1.1]), Function.update_eq_self]

def gc (n : ℕ) (hl : 0 < l) (hn : l ≤ n) (ξ : Fin l → ℝ) : GL (Fin n) ℝ := up hn (ga hl (cl hl ξ) (cl_pos hl ξ))

theorem gc_eq (hl : 0 < l) (hn : l ≤ n) {F : (Fin l → ℝ) → ℂ} (hF : Bump l F) {ξ : Fin l → ℝ} (h : F ξ ≠ 0) :
    gam n l ξ = gc n hl hn ξ := by
  unfold gc
  rw [← gam_eq hl hn, cl_eq hl hF h]

theorem rw_cont : Continuous fun ξ : Fin l → ℝ => rwM l l ξ := by
  refine continuous_matrix fun a b => ?_
  simp only [rwM, of_apply]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

theorem gc_cont (hl : 0 < l) (hn : l ≤ n) : Continuous (gc n hl hn) := by
  refine (cont_up hn).comp ?_
  rw [Units.continuous_iff]
  refine ⟨rw_cont.comp (cl_cont hl), ?_⟩
  have e : (fun ξ : Fin l → ℝ => ((ga hl (cl hl ξ) (cl_pos hl ξ))⁻¹ : GL (Fin l) ℝ).val) =
      fun ξ => (cl hl ξ (la hl))⁻¹ • (rwM l l (cl hl ξ)).adjugate := by
    funext ξ
    rw [coe_units_inv, ga_val_eq_rwM, Matrix.inv_def, det_rw hl, Ring.inverse_eq_inv']
  rw [e]
  exact (((continuous_apply _).comp (cl_cont hl)).inv₀ (cl_pos hl)).smul (rw_cont.comp (cl_cont hl)).matrix_adjugate

end GeneralLinearForms.GodementJacquet.OscillatoryIntegralDerivative
