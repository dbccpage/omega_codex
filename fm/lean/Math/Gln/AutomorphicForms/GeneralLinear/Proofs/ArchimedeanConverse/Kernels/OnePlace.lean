import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FactorisableVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Level.Kernel

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseKernelExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.LevelKernel₂

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

def toU {ι : Type} [Fintype ι] [Unique ι] (A : UniformInfinitePlaces k ℝ ι) : UniformInfinitePlaces k ℝ Unit where
  E := A.E.trans ((RingEquiv.piUnique (fun _ : ι => ℝ)).trans (RingEquiv.piUnique (fun _ : Unit => ℝ)).symm)
  cont := continuous_pi fun _ => (continuous_apply default).comp A.cont
  conti := A.conti.comp (continuous_pi fun _ => continuous_apply ())
  psi x := by rw [A.psi, Fintype.prod_unique, Fintype.prod_unique]; rfl
  nrm x := by rw [A.nrm, Fintype.prod_unique, Fintype.prod_unique]; rfl

theorem norm_equiv_symm_le [IsTotallyReal k] (A : UniformInfinitePlaces k ℝ Unit) (t : ℝ) : ‖(ee A).symm t‖ ≤ ‖t‖ := by
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_)
  · have h : ((Pi.evalRingHom (fun _ : {w : InfinitePlace k // w.IsReal} => ℝ) w).comp
        ((RingHom.fst _ ({w : InfinitePlace k // w.IsComplex} → ℂ)).comp (ee A).symm.toRingHom)) = RingHom.id ℝ := Subsingleton.elim _ _
    have h2 : ((ee A).symm t).1 w = t := DFunLike.congr_fun h t
    rw [h2]
  · exact absurd (IsTotallyReal.isReal w.1) (InfinitePlace.not_isReal_iff_isComplex.2 w.2)

theorem opNorm_le_of_row_sum_le (M : Matrix (Fin n) (Fin n) (EE k)) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ∑ j, ‖M i j‖ ≤ c) : ‖M‖ ≤ c := by
  rw [Matrix.linfty_opNorm_def]
  lift c to NNReal using hc
  rw [NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe]; push_cast; exact h i

theorem ent_s (A : UniformInfinitePlaces k ℝ Unit) (y : GL (Fin n) ℝ) (i j : Fin n) : (((GLSinglePlaceMulEquiv A).symm y).val - 1) i j = (ee A).symm ((y.val - 1) i j) := by
  have e : ((GLSinglePlaceMulEquiv A).symm y).val i j = (ee A).symm (y.val i j) := rfl
  rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, e, one_apply, one_apply]
  split_ifs <;> simp

theorem nrm_a [IsTotallyReal k] (A : UniformInfinitePlaces k ℝ Unit) (y : GL (Fin n) ℝ) : ‖((GLSinglePlaceMulEquiv A).symm y).val - 1‖ ≤ ∑ i, ∑ j, ‖(y.val - 1) i j‖ := by
  refine opNorm_le_of_row_sum_le _ (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) fun i => ?_
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (Finset.single_le_sum (f := fun i => ∑ j, ‖(y.val - 1) i j‖)
    (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i))
  rw [ent_s]; exact norm_equiv_symm_le A _

theorem nrm_b [IsTotallyReal k] (A : UniformInfinitePlaces k ℝ Unit) (y : GL (Fin n) ℝ) (h : ∀ i j, ‖(y.val - 1) i j‖ ≤ 1 / (2 * n)) : ‖((GLSinglePlaceMulEquiv A).symm y).val - 1‖ ≤ 1 / 2 := by
  refine opNorm_le_of_row_sum_le _ (by norm_num) fun i => ?_
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
  calc ∑ j, ‖(((GLSinglePlaceMulEquiv A).symm y).val - 1) i j‖ ≤ ∑ _j : Fin n, (1 / (2 * n) : ℝ) :=
        Finset.sum_le_sum fun j _ => by rw [ent_s]; exact (norm_equiv_symm_le A _).trans (h i j)
    _ = 1 / 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

end GeneralLinearForms.Proofs₂.ConverseKernelExistence
