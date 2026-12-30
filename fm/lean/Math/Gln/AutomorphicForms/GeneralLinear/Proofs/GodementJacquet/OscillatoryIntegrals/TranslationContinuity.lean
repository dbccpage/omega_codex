import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.OscillatoryIntegrals.ColumnContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OscillatoryIntegralSmoothness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.ConvolutionRealPlace (un toUnit_val_of_isUnit continuousOn_toUnit isOpen_U ent_le exists_one_le_entryBound₂ smooth_zero_function wd_cons wd_smul smooth_smul_function smooth_wordDeriv_forall cont_wd)

variable {n l : ℕ}

def ee (l : ℕ) : Fin l → ℝ := fun a => if a.val + 1 = l then 1 else 0

theorem tsupport_subset_closedBall_of_bump {F : (Fin l → ℝ) → ℂ} (hF : Bump l F) : tsupport F ⊆ Metric.closedBall (ee l) (1 / 2) :=
  closure_minimal (fun ξ hξ => by rw [Metric.mem_closedBall, dist_eq_norm]; exact hF.2 ξ hξ) Metric.isClosed_closedBall

theorem bump_cpt {F : (Fin l → ℝ) → ℂ} (hF : Bump l F) : HasCompactSupport F :=
  (isCompact_closedBall (ee l) (1 / 2)).of_isClosed_subset (isClosed_tsupport F) (tsupport_subset_closedBall_of_bump hF)

theorem bump_cont {F : (Fin l → ℝ) → ℂ} (hF : Bump l F) : Continuous F := hF.1.continuous

theorem continuous_rwM : Continuous fun ξ : Fin l → ℝ => (rwM n l ξ : Mx n ℝ) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [rwM, of_apply]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

def U1 (n l : ℕ) : Set (Fin l → ℝ) := {ξ | IsUnit (of (rwM n l ξ : Mx n ℝ))}

theorem U1_open : IsOpen (U1 n l) := isOpen_U.preimage continuous_rwM

theorem ball_U1 {ξ : Fin l → ℝ} (hξ : ξ ∈ Metric.closedBall (ee l) (1 / 2)) : ξ ∈ U1 n l := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hξ
  show IsUnit (of (rwM n l ξ : Mx n ℝ))
  have hM : of (rwM n l ξ : Mx n ℝ) = rwM n l ξ := rfl
  rw [hM, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have htri : (rwM n l ξ).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : i < j := hij
    simp only [rwM, of_apply]
    split_ifs with h1 h2
    · exfalso; have := hij'; omega
    · rfl
    · exact absurd ‹i = j› (ne_of_lt hij')
    · rfl
  rw [Matrix.det_of_isLowerTriangular _ htri, Finset.prod_ne_zero_iff]
  intro i _
  simp only [rwM, of_apply]
  split_ifs with h1 h2
  · have hb := norm_le_pi_norm (ξ - ee l) ⟨i, h2⟩
    have he : ee l ⟨i, h2⟩ = 1 := by simp [ee, h1]
    rw [Pi.sub_apply, he, Real.norm_eq_abs] at hb
    have := (abs_le.1 (hb.trans hξ)).1
    linarith
  · exfalso; omega
  · exact one_ne_zero

theorem tsupport_subset_U1_of_bump (hln : l < n) {F : (Fin l → ℝ) → ℂ} (hF : Bump l F) : tsupport F ⊆ U1 n l :=
  fun _ h => ball_U1 (tsupport_subset_closedBall_of_bump hF h)

theorem gam_eq (ξ : Fin l → ℝ) : gam n l ξ = un (rwM n l ξ : Mx n ℝ) := rfl

theorem gam_cont : ContinuousOn (gam n l) (U1 n l) := by
  have : gam n l = fun ξ => un (rwM n l ξ : Mx n ℝ) := funext gam_eq
  rw [this]
  exact continuousOn_toUnit.comp continuous_rwM.continuousOn fun ξ h => h

def kk (n l : ℕ) (x ξ : Fin l → ℝ) : GL (Fin n) ℝ := col l x * (gam n l ξ)⁻¹

theorem continuousOn_kk₂ : ContinuousOn (fun p : (Fin l → ℝ) × (Fin l → ℝ) => kk n l p.1 p.2) (Set.univ ×ˢ U1 n l) := by
  refine ((col_cont l).comp continuous_fst).continuousOn.mul ?_
  exact (gam_cont.comp continuous_snd.continuousOn fun p h => h.2).inv

end GeneralLinearForms.GodementJacquet.OscillatoryIntegralSmoothness
