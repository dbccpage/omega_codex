import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BumpFunctions.TriangularDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.ExtensionByZero

open Matrix Topology
open scoped Pointwise

namespace GeneralLinearForms.GodementJacquet.BigCellBumpFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {n : ℕ}

open scoped Classical in
noncomputable def uu (x : Mx n ℝ) : GL (Fin n) ℝ := if h : IsUnit (of x) then h.unit else 1

theorem real_unitOfMatrix_val {x : Mx n ℝ} (h : IsUnit (of x)) : (uu x).val = of x := by
  unfold uu; rw [dif_pos h]; exact h.unit_spec

theorem continuousOn_real_unitOfMatrix : ContinuousOn (uu (n := n)) {x | IsUnit (of x)} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : Set.domRestrict {x : Mx n ℝ | IsUnit (of x)} (uu (n := n)) =
      fun y : {x : Mx n ℝ | IsUnit (of x)} => (y.2 : IsUnit (of y.1)).unit := by
    funext y
    show uu y.1 = _
    unfold uu; rw [dif_pos (show IsUnit (of y.1) from y.2)]
  rw [this]; exact GeneralLinearForms.GodementJacquet.ZetaIntegrability.cont_unit

def UpperTriangularSet₂ : Set (GL (Fin n) ℝ) := {b | ∀ a c : Fin n, c < a → b.val a c = 0}

def UnipotentNeighbourhood (η : ℝ) : Set (GL (Fin n) ℝ) := {z | Uni z ∧ ∀ a c, |z.val a c - (1 : Matrix (Fin n) (Fin n) ℝ) a c| ≤ η}

theorem isClosed_upperTriangularSet₂ : IsClosed (UpperTriangularSet₂ (n := n)) := by
  unfold UpperTriangularSet₂
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun c => isClosed_iInter fun _ =>
    isClosed_eq (Units.continuous_val.matrix_elem a c) continuous_const

theorem isCompact_Om₂ (η : ℝ) (hη : 0 ≤ η) : IsCompact (UnipotentNeighbourhood (n := n) η) := by
  let M : Set (Mx n ℝ) := {x | (∀ a c, c ≤ a → x a c = (1 : Matrix (Fin n) (Fin n) ℝ) a c) ∧
    ∀ a c, |x a c - (1 : Matrix (Fin n) (Fin n) ℝ) a c| ≤ η}
  have hunit : ∀ x ∈ M, IsUnit (of x) := by
    intro x hx
    rw [isUnit_iff_isUnit_det, upper_det (fun a c h => by
      rw [of_apply, hx.1 a c h.le, one_apply_ne (ne_of_gt h)])]
    apply isUnit_iff_ne_zero.mpr
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [of_apply, hx.1 i i le_rfl, one_apply_eq]; exact one_ne_zero
  have hM : IsCompact M := by
    apply Metric.isCompact_of_isClosed_isBounded
    · simp only [M, Set.ofPred_and, Set.ofPred_forall]
      apply IsClosed.inter
      · exact isClosed_iInter fun a => isClosed_iInter fun c => isClosed_iInter fun _ =>
          isClosed_eq ((continuous_apply c).comp (continuous_apply a)) continuous_const
      · exact isClosed_iInter fun a => isClosed_iInter fun c =>
          isClosed_le (by fun_prop) continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1 + η, fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun a => (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun c => ?_
      have h1 := hx.2 a c
      have h2 : |(1 : Matrix (Fin n) (Fin n) ℝ) a c| ≤ 1 := by
        rw [one_apply]; split_ifs <;> simp
      rw [Real.norm_eq_abs]
      have := abs_sub_abs_le_abs_sub (x a c) ((1 : Matrix (Fin n) (Fin n) ℝ) a c)
      linarith
  have himg : UnipotentNeighbourhood (n := n) η = uu '' M := by
    ext z
    constructor
    · rintro ⟨hz, hb⟩
      refine ⟨of.symm z.val, ⟨fun a c h => ?_, hb⟩, ?_⟩
      · exact hz a c h
      · apply Units.ext
        rw [real_unitOfMatrix_val (by simp)]; rfl
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun a c h => ?_, fun a c => ?_⟩
      · rw [real_unitOfMatrix_val (hunit x hx)]; exact hx.1 a c h
      · rw [real_unitOfMatrix_val (hunit x hx)]; exact hx.2 a c
  rw [himg]
  exact hM.image_of_continuousOn (continuousOn_real_unitOfMatrix.mono hunit)

theorem cell_closed (w : GL (Fin n) ℝ) (η : ℝ) (hη : 0 ≤ η) :
    IsClosed ((UpperTriangularSet₂ (n := n)) * ((fun z => w * z) '' UnipotentNeighbourhood (n := n) η)) :=
  isClosed_upperTriangularSet₂.mul_right_of_isCompact ((isCompact_Om₂ η hη).image (continuous_const.mul continuous_id))

theorem eventually_out (S : Set (GL (Fin n) ℝ)) (hS : IsClosed S) {x0 : Mx n ℝ} (h0 : IsUnit (of x0))
    (hx0 : uu x0 ∉ S) : ∀ᶠ x in 𝓝 x0, uu x ∉ S := by
  have hD : IsOpen {x : Mx n ℝ | IsUnit (of x)} := by
    have : {x : Mx n ℝ | IsUnit (of x)} = (fun x : Mx n ℝ => (of x).det) ⁻¹' {0}ᶜ := by
      ext x; simp [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rw [this]; exact isOpen_compl_singleton.preimage GeneralLinearForms.GodementJacquet.ZetaIntegrability.cont_det
  have hc : ContinuousAt uu x0 := continuousOn_real_unitOfMatrix.continuousAt (hD.mem_nhds h0)
  exact hc.preimage_mem_nhds (hS.isOpen_compl.mem_nhds hx0)

end

end GeneralLinearForms.GodementJacquet.BigCellBumpFunction
