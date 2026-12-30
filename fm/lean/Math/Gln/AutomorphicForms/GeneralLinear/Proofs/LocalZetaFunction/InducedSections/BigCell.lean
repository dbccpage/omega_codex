import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.EisensteinFactorization
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.Classes
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.BlockCriterion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedSectionBigCell
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.BigCellClasses (io bigCell_class_injective out_eq unipotent_mul_block_mem_parabolic localComponent_rational₂)
open GeneralLinearForms.Proofs₂.EisensteinSectionContinuity (mC cell_iff)

theorem main : AdelicAnalysis.St_bas → EisensteinSums.BigCellFactorsUnique → EisensteinSums.St_cell → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → EisensteinSumOverOpenCell := by
  intro hb hU _ _ _ _ _ _ _ _ _ _ k _ _ v i f hQ hf g hg
  unfold eis
  rw [← (bigCell_class_injective hU).tsum_eq (f := fun γ : RationalParabolicCosets k i 1 => f (rat γ.out * g))]
  · refine tsum_congr fun ξ => ?_
    obtain ⟨q, hq, e⟩ := out_eq (wb i 1 * uni ξ)
    show f (rat (Quotient.mk (QuotientGroup.rightRel (RationalParabolicSubgroup k i 1)) (wb i 1 * uni ξ)).out * g) = _
    rw [e, map_mul, mul_assoc, hQ q hq]
  · intro γ hγ
    have h0 : f (rat γ.out * g) ≠ 0 := hγ
    have h1 := hf _ h0
    unfold lr at h1
    rw [map_mul, localComponent_rational₂ hb, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (i + 1))] at h1
    · have g00 : (gv v g).val 0 0 = 1 := by rw [hg 0 0 le_rfl]; simp
      rw [g00, mul_one] at h1
      have h2 : γ.out.val (Fin.last i) 0 ≠ 0 := by
        intro h3
        apply h1
        show algebraMap k (v.adicCompletion k) (γ.out.val (Fin.last i) 0) = 0
        rw [h3, map_zero]
      have hu : IsUnit (mC (i := i) (l := 1) γ.out.val) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, isUnit_iff_ne_zero]
        have e1 : (finSumFinEquiv (Sum.inr (0 : Fin 1)) : Fin (i + 1)) = Fin.last i := by apply Fin.ext; simp
        have e2 : eC i 1 (Sum.inl (0 : Fin 1)) = (0 : Fin (i + 1)) := by apply Fin.ext; rw [val_eC_inl]; simp
        simp only [mC, submatrix_apply, Function.comp, e1, e2]
        exact h2
      obtain ⟨u, a, d, ξ, e⟩ := (cell_iff γ.out).2 hu
      refine ⟨ξ, ?_⟩
      rw [← Quotient.out_eq γ]
      refine Quotient.sound ?_
      show QuotientGroup.rightRel (RationalParabolicSubgroup k i 1) _ _
      rw [QuotientGroup.rightRel_apply]
      have : γ.out * (wb i 1 * uni ξ)⁻¹ = uni u * bl a d := by nth_rewrite 1 [e]; group
      rw [this]; exact unipotent_mul_block_mem_parabolic _ _ _
    · intro b _ hb0
      have : (gv v g).val b 0 = 0 := by rw [hg b 0 (Fin.zero_le b), if_neg hb0]
      rw [this, mul_zero]
    · simp

end GeneralLinearForms.Proofs₂.InducedSectionBigCell
