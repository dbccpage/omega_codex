import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceIntegrand.SmoothnessLemmas
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix NumberField
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.BlockRightDerivatives
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.SD ArtinGalois.AutomorphicHeckeAnalysis.SlicePointwiseRegularity
open ArtinGaloisProofs.ThetaRegularity ArtinGaloisProofs.ArchimedeanLieRegularity

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {k : Fld} [NumberField k] [IsCMField k]

theorem place_expand (g : GlobalChoices k) {N r : ℕ} (hrN : r ≤ N) (E : InfinitePlace k → Matrix (Fin N) (Fin N) ℂ → ℂ)
    (hE : ∀ w, ContDiffOn ℝ ∞ (E w) (invertibleMatrices₂ N)) (d : List (LieAlgebraBasisIndex k r)) (w : InfinitePlace k) (a : RamanujanSelberg.G k r) (b : SliceIntegrationDomain g N r) :
    iteratedRightLieDeriv (wordLettersAt d w) (fun A => E w (ArtinGaloisProofs.SliceMinorEstimates.blk A * cI w (uu g N r b))) (cI w a) =
      ∑ word : Fin (d.filter fun y => decide (y.1 = w)).length → Fin N × Fin N × Bool,
        ((∏ i, cf hrN (cI w (uu g N r b)) ((d.filter fun y => decide (y.1 = w)).get i).2 (word i) : ℝ) : ℂ) *
        iteratedRightLieDeriv (List.ofFn fun i => ElementaryBasisMatrix (word i)) (E w) (ArtinGaloisProofs.SliceMinorEstimates.blk (cI w a) * cI w (uu g N r b)) := by
  rw [chain hrN _ (archComponent_unipotent_invertible g b w) (cI_uu_mul_bz g b w) (E w) (hE w) _ _ (archComponent_mem_invertibleMatrices w a), wordLettersAt_eq, List.map_map]
  exact expand ElementaryBasisMatrix (fun y : LieAlgebraBasisIndex k r => bz (ElementaryBasisMatrix y.2) * cI w (uu g N r b))
    (fun y e => cf hrN (cI w (uu g N r b)) y.2 e) (fun y => expand_letter hrN _ y.2) (E w) (hE w) _ _
    (blk_mem hrN (archComponent_mem_invertibleMatrices w a) (archComponent_unipotent_invertible g b w))

set_option maxHeartbeats 800000 in
theorem smooth_holds : ArtinGalois.AutomorphicHeckeAnalysis.SlicePointwiseRegularity.Smooth := by
  intro hcs k _ _ g n κ l Φa hA p j
  obtain ⟨x, Φ, v, hΦa, hw⟩ := hA
  have hEB : ∀ (w : InfinitePlace k) (L : List (Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)), ∃ K : ℝ, 0 ≤ K ∧
      ∀ S : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ, S * S.map star = 1 →
        ContDiffOn ℝ ∞ (ArchimedeanDeterminantFactor p (Φ w) S) (invertibleMatrices₂ (2 * n + 1)) ∧
        ‖iteratedRightLieDeriv L (ArchimedeanDeterminantFactor p (Φ w) S) 1‖ ≤ K * ArtinGalois.KA.entrywiseNorm S ^ (-(κ : ℝ)) := fun w L => by
    obtain ⟨-, -, hv, ⟨μ, hμ, -, hΦ⟩, hbd⟩ := hw w
    exact exists_uniform_bound_Ew (Φ w) (v w) hv μ hΦ κ hbd p L
  choose K hK0 hK using hEB
  let Kb : InfinitePlace k → ℝ := fun w => ∑ m ∈ Finset.range (j + 1),
    ∑ word : Fin m → Fin (2 * n + 1) × Fin (2 * n + 1) × Bool, K w (List.ofFn fun i => ElementaryBasisMatrix (word i))
  have hKb0 : ∀ w, 0 ≤ Kb w := fun w => Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun _ _ => hK0 w _
  refine ⟨‖x‖ * 2 ^ j * ∏ w, Kb w, fun r hr d hd => ?_⟩
  obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.1 hr
  have hrN : r ≤ 2 * n + 1 := by omega
  have h2 : 2 * r ≤ 2 * n + 1 := by omega
  let E : InfinitePlace k → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ → ℂ := fun w =>
    ArchimedeanDeterminantFactor p (Φ w) (cI w (GlobalChoices.un (ArtinGaloisProofs.SliceMinorEstimates.adelicSliceBasePoint (k := k) (2 * n + 1) r)))
  have hE : ∀ w, ContDiffOn ℝ ∞ (E w) (invertibleMatrices₂ (2 * n + 1)) := fun w => (hK w [] _ (S0_unit hcs g h2 w)).1
  have hHs : ∀ b, SmoothIntegrandFactor g (2 * n + 1) r Φa p b = fun a => x * ∏ w,
      E w (ArtinGaloisProofs.SliceMinorEstimates.blk (cI w a) * cI w (uu g (2 * n + 1) r b)) := fun b => by
    funext a
    unfold SmoothIntegrandFactor
    rw [hΦa]
    simp only [E, ArchimedeanDeterminantFactor, hq_blk_mul_eq_norm_det_sq_rpow hrN, archComponent_slicePoint hcs g hrN]
    rw [Finset.prod_mul_distrib, abI, ← Real.finsetProd_rpow _ _ (fun w _ => by positivity), Complex.ofReal_prod]
    ring
  have hder : ∀ b, der d (SmoothIntegrandFactor g (2 * n + 1) r Φa p b) = fun a => x * ∏ w,
      iteratedRightLieDeriv (wordLettersAt d w) (fun A => E w (ArtinGaloisProofs.SliceMinorEstimates.blk A * cI w (uu g (2 * n + 1) r b))) (cI w a) := fun b => by
    rw [hHs b]
    refine (der_fact (k := k) x (fun w A => E w (ArtinGaloisProofs.SliceMinorEstimates.blk A * cI w (uu g (2 * n + 1) r b))) d).trans ?_
    funext a; simp only [wordDerivAt_eq]
  have hchain : ∀ b w A, A ∈ invertibleMatrices₂ r →
      iteratedRightLieDeriv (wordLettersAt d w) (fun A => E w (ArtinGaloisProofs.SliceMinorEstimates.blk A * cI w (uu g (2 * n + 1) r b))) A =
        iteratedRightLieDeriv ((d.filter fun y => decide (y.1 = w)).map fun y => bz (ElementaryBasisMatrix y.2) * cI w (uu g (2 * n + 1) r b)) (E w)
          (ArtinGaloisProofs.SliceMinorEstimates.blk A * cI w (uu g (2 * n + 1) r b)) := fun b w A hA => by
    rw [chain hrN _ (archComponent_unipotent_invertible g b w) (cI_uu_mul_bz g b w) (E w) (hE w) _ A hA, wordLettersAt_eq, List.map_map]
    rfl
  have hD : ∀ b w, ContDiffOn ℝ ∞ (iteratedRightLieDeriv (wordLettersAt d w) (fun A => E w (ArtinGaloisProofs.SliceMinorEstimates.blk A * cI w (uu g (2 * n + 1) r b))))
      (invertibleMatrices₂ r) := fun b w =>
    contDiffOn_iteratedRightLieDeriv _ ((hE w).comp (contDiff_matrix_mul₂ contDiff_block contDiff_const).contDiffOn
      fun A hA => blk_mem hrN hA (archComponent_unipotent_invertible g b w)) _
  refine ⟨fun a b => ?_, fun b => ?_, fun a => ?_, fun y a b => ?_⟩
  · have hTB := ArtinGaloisProofs.SliceMajorantDecay.zero_le_TB g (2 * n + 1) r b
    set T : ℝ := 2 * (1 + ArchimedeanRowSize g (2 * n + 1) r b) with hT
    have hT0 : 0 ≤ T := by positivity
    have hpw : ∀ w, ‖iteratedRightLieDeriv (wordLettersAt d w) (fun A => E w (ArtinGaloisProofs.SliceMinorEstimates.blk A * cI w (uu g (2 * n + 1) r b))) (cI w a)‖ ≤
        T ^ (d.filter fun y => decide (y.1 = w)).length * ((‖(cI w a).det‖ ^ 2) ^ p *
          (Kb w * ArtinGalois.KA.entrywiseNorm (cI w (sP g (2 * n + 1) r a b)) ^ (-(κ : ℝ)))) := by
      intro w
      rw [hchain b w _ (archComponent_mem_invertibleMatrices w a)]
      refine (expand_bound ElementaryBasisMatrix (fun y : LieAlgebraBasisIndex k r => bz (ElementaryBasisMatrix y.2) * cI w (uu g (2 * n + 1) r b))
        (fun y e => cf hrN (cI w (uu g (2 * n + 1) r b)) y.2 e) (fun y => expand_letter hrN _ y.2) (E w) (hE w) _ _
        (blk_mem hrN (archComponent_mem_invertibleMatrices w a) (archComponent_unipotent_invertible g b w)) T ?_).trans ?_
      · intro y _
        refine (sum_abs_coeff_le_row_norm hrN _ y.2).trans ?_
        have := sum_norm_unipotent_row_le g hrN b w y.2.2.1
        linarith
      · refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hT0 _)
        have hS' := archComponent_mul_conj_eq_one hcs g (slicePoint_mem_symmetricSpace hcs g h2 a b) w
        rw [archComponent_slicePoint hcs g hrN] at hS'
        set L := (d.filter fun y => decide (y.1 = w)).length with hL
        have hLj : L ≤ j := (List.length_filter_le _ _).trans hd
        have hm0 : 0 ≤ ArtinGalois.KA.entrywiseNorm (cI w (sP g (2 * n + 1) r a b)) ^ (-(κ : ℝ)) :=
          Real.rpow_nonneg (ArtinGaloisProofs.ThetaRegularity.mnorm_nonneg _) _
        have hh0 : 0 ≤ (‖(cI w a).det‖ ^ 2) ^ p := by positivity
        calc ∑ word : Fin L → Fin (2 * n + 1) × Fin (2 * n + 1) × Bool,
              ‖iteratedRightLieDeriv (List.ofFn fun i => ElementaryBasisMatrix (word i)) (E w)
                (ArtinGaloisProofs.SliceMinorEstimates.blk (cI w a) * cI w (uu g (2 * n + 1) r b))‖
            ≤ ∑ word : Fin L → Fin (2 * n + 1) × Fin (2 * n + 1) × Bool, (‖(cI w a).det‖ ^ 2) ^ p *
                (K w (List.ofFn fun i => ElementaryBasisMatrix (word i)) * ArtinGalois.KA.entrywiseNorm (cI w (sP g (2 * n + 1) r a b)) ^ (-(κ : ℝ))) := by
              refine Finset.sum_le_sum fun word _ => ?_
              dsimp only [E]
              rw [iteratedRightLieDeriv_Ew_eq_hq_mul, norm_mul, hq_blk_mul_eq_norm_det_sq_rpow hrN, Complex.norm_real, Real.norm_of_nonneg hh0]
              refine mul_le_mul_of_nonneg_left ?_ hh0
              have := (hK w (List.ofFn fun i => ElementaryBasisMatrix (word i)) _ hS').2
              rw [archComponent_slicePoint hcs g hrN]
              exact this
          _ = (‖(cI w a).det‖ ^ 2) ^ p * ((∑ word : Fin L → Fin (2 * n + 1) × Fin (2 * n + 1) × Bool,
                K w (List.ofFn fun i => ElementaryBasisMatrix (word i))) * ArtinGalois.KA.entrywiseNorm (cI w (sP g (2 * n + 1) r a b)) ^ (-(κ : ℝ))) := by
              rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hm0) hh0
              exact Finset.single_le_sum (f := fun m => ∑ word : Fin m → Fin (2 * n + 1) × Fin (2 * n + 1) × Bool,
                K w (List.ofFn fun i => ElementaryBasisMatrix (word i))) (fun m _ => Finset.sum_nonneg fun _ _ => hK0 w _)
                (Finset.mem_range.2 (by omega))
    rw [hder b, norm_mul, norm_prod]
    have hm0 : ∀ w, 0 ≤ ArtinGalois.KA.entrywiseNorm (cI w (sP g (2 * n + 1) r a b)) ^ (-(κ : ℝ)) := fun w =>
      Real.rpow_nonneg (ArtinGaloisProofs.ThetaRegularity.mnorm_nonneg _) _
    have hQ : 0 ≤ ‖x‖ * (1 + ArchimedeanRowSize g (2 * n + 1) r b) ^ d.length * abI a ^ p * (∏ w, Kb w) *
        ∏ w, ArtinGalois.KA.entrywiseNorm (cI w (sP g (2 * n + 1) r a b)) ^ (-(κ : ℝ)) := by
      have := archimedeanAbs_pos a
      have h1 : 0 ≤ ∏ w, Kb w := Finset.prod_nonneg fun w _ => hKb0 w
      have h2 : 0 ≤ ∏ w, ArtinGalois.KA.entrywiseNorm (cI w (sP g (2 * n + 1) r a b)) ^ (-(κ : ℝ)) :=
        Finset.prod_nonneg fun w _ => hm0 w
      positivity
    calc ‖x‖ * ∏ w, ‖iteratedRightLieDeriv (wordLettersAt d w) (fun A => E w (ArtinGaloisProofs.SliceMinorEstimates.blk A * cI w (uu g (2 * n + 1) r b))) (cI w a)‖
        ≤ ‖x‖ * ∏ w, (T ^ (d.filter fun y => decide (y.1 = w)).length * ((‖(cI w a).det‖ ^ 2) ^ p *
          (Kb w * ArtinGalois.KA.entrywiseNorm (cI w (sP g (2 * n + 1) r a b)) ^ (-(κ : ℝ))))) :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun w _ => norm_nonneg _) fun w _ => hpw w) (norm_nonneg _)
      _ = 2 ^ d.length * (‖x‖ * (1 + ArchimedeanRowSize g (2 * n + 1) r b) ^ d.length * abI a ^ p * (∏ w, Kb w) *
          ∏ w, ArtinGalois.KA.entrywiseNorm (cI w (sP g (2 * n + 1) r a b)) ^ (-(κ : ℝ))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
            len_filter, abI, ← Real.finsetProd_rpow _ _ (fun w _ => by positivity), hT, mul_pow]
          ring
      _ ≤ 2 ^ j * (‖x‖ * (1 + ArchimedeanRowSize g (2 * n + 1) r b) ^ d.length * abI a ^ p * (∏ w, Kb w) *
          ∏ w, ArtinGalois.KA.entrywiseNorm (cI w (sP g (2 * n + 1) r a b)) ^ (-(κ : ℝ))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hd) hQ
      _ = _ := by ring
  · rw [hder b]
    exact continuous_const.mul (continuous_finsetProd _ fun w _ =>
      (hD b w).continuousOn.comp_continuous (continuous_archComponent₂ w) fun y => archComponent_mem_invertibleMatrices w y)
  · have e : (fun b => der d (SmoothIntegrandFactor g (2 * n + 1) r Φa p b) a) = fun b => x * ∏ w,
        ∑ word : Fin (d.filter fun y => decide (y.1 = w)).length → Fin (2 * n + 1) × Fin (2 * n + 1) × Bool,
          ((∏ i, cf hrN (cI w (uu g (2 * n + 1) r b)) ((d.filter fun y => decide (y.1 = w)).get i).2 (word i) : ℝ) : ℂ) *
          iteratedRightLieDeriv (List.ofFn fun i => ElementaryBasisMatrix (word i)) (E w) (ArtinGaloisProofs.SliceMinorEstimates.blk (cI w a) * cI w (uu g (2 * n + 1) r b)) := by
      funext b
      rw [hder b]
      exact congrArg (x * ·) (Finset.prod_congr rfl fun w _ => place_expand g hrN E hE d w a b)
    rw [e]
    refine continuous_const.mul (continuous_finsetProd _ fun w _ => continuous_finsetSum _ fun word _ => ?_)
    have hU : Continuous fun b : SliceIntegrationDomain g (2 * n + 1) r => cI w (uu g (2 * n + 1) r b) :=
      continuous_pi fun i => continuous_pi fun j => continuous_archComponent_unipotent g w i j
    have hcf : ∀ (y : Fin r × Fin r × Bool) (e : Fin (2 * n + 1) × Fin (2 * n + 1) × Bool),
        Continuous fun b : SliceIntegrationDomain g (2 * n + 1) r => cf hrN (cI w (uu g (2 * n + 1) r b)) y e := by
      intro y e
      unfold cf
      split_ifs <;> first
        | exact continuous_const
        | exact Complex.continuous_im.comp (continuous_const.mul (continuous_archComponent_unipotent g w _ _))
        | exact Complex.continuous_re.comp (continuous_const.mul (continuous_archComponent_unipotent g w _ _))
    refine (Complex.continuous_ofReal.comp (continuous_finsetProd _ fun i _ => hcf _ _)).mul ?_
    exact (contDiffOn_iteratedRightLieDeriv (E w) (hE w) _).continuousOn.comp_continuous (continuous_const.matrix_mul hU)
      fun b => blk_mem hrN (archComponent_mem_invertibleMatrices w a) (archComponent_unipotent_invertible g b w)
  · rw [hder b]
    simp only [eT, archComponent_mul_exp]
    refine (differentiableAt_const x).mul (DifferentiableAt.fun_finsetProd fun w _ => ?_)
    by_cases h : y.1 = w
    · simp only [h, if_true]
      have h0 : cI w a * NormedSpace.exp (((0 : ℝ) : ℂ) • LieAlgebraBasisIndex.X y) = cI w a := by rw [exp_zero', Matrix.mul_one]
      have hg : DifferentiableAt ℝ (iteratedRightLieDeriv (wordLettersAt d w) (fun A => E w (ArtinGaloisProofs.SliceMinorEstimates.blk A * cI w (uu g (2 * n + 1) r b))))
          (cI w a * NormedSpace.exp (((0 : ℝ) : ℂ) • LieAlgebraBasisIndex.X y)) := by
        rw [h0]; exact ((hD b w).differentiableOn (by simp)).differentiableAt (isOpen_invertibleMatrices.mem_nhds (archComponent_mem_invertibleMatrices w a))
      exact hg.comp (0 : ℝ) (path_deriv (cI w a) (LieAlgebraBasisIndex.X y)).differentiableAt
    · simp only [h, if_false, Matrix.mul_one]
      exact differentiableAt_const _

end ArtinGaloisProofs.BlockRightDerivatives
