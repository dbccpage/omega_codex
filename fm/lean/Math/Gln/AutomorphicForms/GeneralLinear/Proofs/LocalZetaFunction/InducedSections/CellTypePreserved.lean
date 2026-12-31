import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedSections.UnipotentSubgroup
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TestFunctionTransforms
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalSectionBigCell
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.BigCellSupportInduction
open GeneralLinearForms.Proofs₂.UnipotentMeanProductFormula (continuous_blockEmbedding₄)
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (blockDiag_mul₄)
open GeneralLinearForms.Proofs₂.LocalSectionOnCell (sectionMulLastRowEntry_on_cell mem_cell_of_sectionMulLastRowEntry_ne_zero)
open GeneralLinearForms.Proofs₂.MirabolicExpansionPart1 (cont_uni)

theorem norm_det_longestWeyl {K : Type} [NormedField K] (n : ℕ) : ‖(wl n : GL (Fin n) K).val.det‖ = 1 := by
  show ‖((1 : Matrix _ _ K).submatrix Fin.revPerm id).det‖ = 1
  rw [det_permute, det_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with h | h <;> rw [h] <;> simp

theorem main : AdelicAnalysis.St_bas → ReductionTheory.St_mat → EisensteinSums.BigCellFactorsUnique → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → RecurrencesAndSeparation.CoefficientTranslationLinearity → SectionKeepsOpenCellType := by
  intro hb hm hU hc hq hlc _ _ _ _ _ _ _ _ _ k _ _ v i R t ξ β U F hβ ht ht1 hUK hF
  haveI : ProperSpace (v.adicCompletion k) := (hlc k v).1
  have hu : ∀ x y : v.adicCompletion k, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := fun x y => (((hb k).nrm v x).2.2 y).2
  have hI : ∀ y ∈ U, ∀ r c, ‖y.val r c‖ ≤ 1 := fun y hy r c => (((hc k i).ko v y).1 (hUK y hy) r c).1
  refine ⟨Up hu U hI t, ?_, GeneralLinearForms.Proofs₂.LocalSectionInduced.main hU hq hm hb k v i R t ξ β F hβ hF.ind, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have key : ∀ g ∈ Up hu U hI t, ∀ a b, ‖g.val a b‖ ≤ 1 := by
      rintro _ ⟨y, hy, x, hx, rfl⟩
      exact norm_lowerEmbedding_mul_unipotent_le_one y (hI y hy) x fun p => (hx p).trans ht1
    intro g hg
    rw [(hc k (i + 1)).ko]
    exact fun a b => ⟨key g hg a b, key g⁻¹ (inv_mem hg) a b⟩
  · rintro _ ⟨y, hy, x, hx, rfl⟩
    exact U_mul (hm _ _) (uni_io_of_uni (hF.uni.1 y hy)) (uni_uni x)
  · have e : (Up hu U hI t : Set (GL (Fin (i + 1)) (v.adicCompletion k))) =
        (fun p : GL (Fin i) (v.adicCompletion k) × (Blk (i + 1) 1 → v.adicCompletion k) => io p.1 * uni p.2) ''
          ((U : Set _) ×ˢ Set.pi Set.univ fun _ => Metric.closedBall 0 ‖t‖) := by
      ext g
      constructor
      · rintro ⟨y, hy, x, hx, rfl⟩
        exact ⟨(y, x), ⟨hy, fun p _ => by simpa using hx p⟩, rfl⟩
      · rintro ⟨⟨y, x⟩, ⟨hy, hx⟩, rfl⟩
        exact ⟨y, hy, x, fun p => by simpa using hx p (Set.mem_univ _), rfl⟩
    rw [e]
    exact (hF.uni.2.1.prod (isCompact_univ_pi fun _ => isCompact_closedBall _ _)).image
      ((continuous_blockEmbedding₄.comp continuous_fst).mul (cont_uni.comp continuous_snd))
  · obtain ⟨t₀, ht₀, h₀⟩ := hF.uni.2.2
    obtain ⟨t', ht', l1, l2⟩ : ∃ t' : v.adicCompletion k, t' ≠ 0 ∧ ‖t'‖ ≤ ‖t‖ ∧ ‖t'‖ ≤ ‖t₀‖ := by
      rcases le_total ‖t‖ ‖t₀‖ with h | h
      · exact ⟨t, ht, le_rfl, h⟩
      · exact ⟨t₀, ht₀, h, le_rfl⟩
    refine ⟨t', ht', fun y hy hy' => ?_⟩
    obtain ⟨y₂, x, hy₂, e, h1, h2⟩ := exists_eq_lowerEmbedding_mul_unipotent y hy
    refine ⟨y₂, h₀ y₂ hy₂ fun a b hab => ?_, x, fun p => ?_, e⟩
    · rw [h1]; exact (hy' _ _ fun h => hab (Fin.succ_injective _ h)).trans l2
    · obtain ⟨a, b, hab, e'⟩ := h2 p
      rw [e']; exact (hy' a b hab).trans l1
  · rintro _ ⟨y, hy, x, hx, rfl⟩
    have e : wl (i + 1) * (io y * uni x) = uni (i := i) 0 * bl (wl i * y) 1 * wb i 1 * uni (i := 1) x := by
      rw [u0, one_mul, ← bl_mul_wb_mul_io, bl_wl_mul_wb_eq_wl_succ]; group
    have d1 : y.val.det = 1 := congrArg Units.val (((hm _ i).z0 y).2.2.2.2.2.2 (hF.uni.1 y hy))
    have d2 : ‖(wl i * y).val.det‖ = 1 := by rw [Units.val_mul, det_mul, d1, mul_one, norm_det_longestWeyl]
    rw [e, sectionMulLastRowEntry_on_cell hU F R t (ξ i) _ _ _ x hx, hF.one y hy, d2]
    simp
  · intro g hg
    obtain ⟨a, d, u, x', rfl, hx⟩ := mem_cell_of_sectionMulLastRowEntry_ne_zero _ _ _ _ _ hg
    rw [sectionMulLastRowEntry_on_cell hU F R t (ξ i) _ _ _ x' hx] at hg
    have hFa : F a ≠ 0 := fun h => hg (by rw [h]; simp)
    obtain ⟨y0, t0, y1, hy1, hy0, rfl⟩ := hF.sup a hFa
    obtain ⟨t', ht'⟩ := exists_blockDiagonal_diagonal_eq_diagonal t0 d
    refine ⟨uni u * bl y0 1, t', io y1 * uni x', ⟨y1, hy1, x', hx, rfl⟩, U_mul (hm _ _) (uni_uni u) (unipotent_blockDiagonal_one hy0), ?_⟩
    have e1 : bl (y0 * dg t0 * wl i) d = bl y0 1 * bl (dg t0) d * bl (wl i) 1 := by
      rw [← blockDiag_mul₄, ← blockDiag_mul₄, one_mul, mul_one]
    rw [← ht', ← bl_wl_mul_wb_eq_wl_succ, mul_assoc (uni u), ← bl_mul_wb_mul_io, e1]
    group

end GeneralLinearForms.Proofs₂.LocalSectionBigCell
