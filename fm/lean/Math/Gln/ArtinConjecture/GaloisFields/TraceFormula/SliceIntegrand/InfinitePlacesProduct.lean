import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceIntegrand.LetterExpansion
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.MinimalSlice
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.SupportBox
import Gln.ArtinConjecture.GaloisFields.Statements.Slices.KernelContinuity
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix NumberField
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.BlockRightDerivatives
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.SD
open ArtinGaloisProofs.ThetaRegularity ArtinGaloisProofs.ArchimedeanLieRegularity

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {k : Fld} [NumberField k] [IsCMField k]

theorem blk_map {N r : ℕ} (f : RamanujanSelberg.Ad k →+* ℂ) (M : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) :
    (ArtinGaloisProofs.SliceMinorEstimates.blk M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)).map f = ArtinGaloisProofs.SliceMinorEstimates.blk (M.map f) := by
  ext i j
  simp only [ArtinGaloisProofs.SliceMinorEstimates.blk, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem archComponent_blockEmbedding {N r : ℕ} (hr : r ≤ N) (w : InfinitePlace k) (a : RamanujanSelberg.G k r) :
    cI w (mm N a) = ArtinGaloisProofs.SliceMinorEstimates.blk (cI w a) := by
  rw [ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_eq_map_archimedeanCoordinateHom, ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_eq_map_archimedeanCoordinateHom]
  have : (mm N a).val = ArtinGaloisProofs.SliceMinorEstimates.blk a.val :=
    ArtinGaloisProofs.SliceMinorEstimates.unitOfMatrix_val₂ _ (ArtinGaloisProofs.SliceMinorEstimates.isUnit_blk hr _ a.isUnit)
  rw [this, blk_map]

theorem unipotent_val (g : GlobalChoices k) {N r : ℕ} (b : SliceIntegrationDomain g N r) : (uu g N r b).val = ArtinGaloisProofs.SliceMinorEstimates.SliceUnipotent g.c b :=
  ArtinGaloisProofs.SliceMinorEstimates.unitOfMatrix_val₂ _ (ArtinGaloisProofs.SliceMinorEstimates.isUnit_unitri _ (ArtinGaloisProofs.SliceMinorEstimates.Umat_apply_diag g.c b)
    (ArtinGaloisProofs.SliceMinorEstimates.Umat_apply_of_gt g.c b))

theorem archComponent_unipotent_apply (g : GlobalChoices k) {N r : ℕ} (b : SliceIntegrationDomain g N r) (w : InfinitePlace k) (i j : Fin N) :
    cI w (uu g N r b) i j = archimedeanCoordinateHom w (ArtinGaloisProofs.SliceMinorEstimates.SliceUnipotent g.c b i j) := by
  rw [ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_eq_map_archimedeanCoordinateHom, unipotent_val]; rfl

theorem archComponent_unipotent_col (g : GlobalChoices k) {N r : ℕ} (b : SliceIntegrationDomain g N r) (w : InfinitePlace k) (i j : Fin N) (hj : j.val < r) :
    cI w (uu g N r b) i j = if i = j then 1 else 0 := by
  rw [archComponent_unipotent_apply]
  split_ifs with h
  · subst h; rw [ArtinGaloisProofs.SliceMinorEstimates.Umat_apply_diag]; exact map_one _
  · rw [ArtinGaloisProofs.SliceMinorEstimates.Umat_eq_zero_of_left_column g.c b i j hj h]; exact map_zero _

theorem archComponent_unipotent_diag (g : GlobalChoices k) {N r : ℕ} (b : SliceIntegrationDomain g N r) (w : InfinitePlace k) (i : Fin N) :
    cI w (uu g N r b) i i = 1 := by
  rw [archComponent_unipotent_apply, ArtinGaloisProofs.SliceMinorEstimates.Umat_apply_diag]; exact map_one _

theorem archComponent_unipotent_below_diag (g : GlobalChoices k) {N r : ℕ} (b : SliceIntegrationDomain g N r) (w : InfinitePlace k) (i j : Fin N) (h : j < i) :
    cI w (uu g N r b) i j = 0 := by
  rw [archComponent_unipotent_apply, ArtinGaloisProofs.SliceMinorEstimates.Umat_apply_of_gt g.c b i j h]; exact map_zero _

theorem det_archComponent_unipotent (g : GlobalChoices k) {N r : ℕ} (b : SliceIntegrationDomain g N r) (w : InfinitePlace k) : (cI w (uu g N r b)).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (fun i j h => archComponent_unipotent_below_diag g b w i j h)]
  simp [archComponent_unipotent_diag]

theorem archComponent_unipotent_invertible (g : GlobalChoices k) {N r : ℕ} (b : SliceIntegrationDomain g N r) (w : InfinitePlace k) : cI w (uu g N r b) ∈ invertibleMatrices₂ N := by
  show IsUnit _; rw [det_archComponent_unipotent]; exact isUnit_one

theorem cI_uu_mul_bz (g : GlobalChoices k) {N r : ℕ} (b : SliceIntegrationDomain g N r) (w : InfinitePlace k) (X : Matrix (Fin r) (Fin r) ℂ) :
    cI w (uu g N r b) * bz X = bz X := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single p]
  · rw [archComponent_unipotent_diag, one_mul]
  · intro m _ hm
    by_cases h : m.val < r
    · rw [archComponent_unipotent_col g b w p m h, if_neg (Ne.symm hm), zero_mul]
    · simp [bz, h]
  · simp

theorem continuous_archComponent_unipotent (g : GlobalChoices k) {N r : ℕ} (w : InfinitePlace k) (i j : Fin N) :
    Continuous fun b : SliceIntegrationDomain g N r => cI w (uu g N r b) i j := by
  have hP : Continuous (archimedeanCoordinateHom (k := k) w) :=
    (continuous_completionEquivComplex w).comp ((continuous_apply w).comp continuous_fst)
  simp only [archComponent_unipotent_apply]
  refine hP.comp ?_
  simp only [ArtinGaloisProofs.SliceMinorEstimates.SliceUnipotent, Matrix.of_apply]
  split_ifs with h1 h2 h3
  · exact continuous_const
  · exact continuous_subtype_val.comp ((continuous_apply _).comp continuous_fst)
  · exact (continuous_apply _).comp continuous_snd
  · exact continuous_const

theorem S0_unit (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {N r : ℕ} (h2 : 2 * r ≤ N) (w : InfinitePlace k) :
    cI w (GlobalChoices.un (ArtinGaloisProofs.SliceMinorEstimates.adelicSliceBasePoint (k := k) N r)) * (cI w (GlobalChoices.un (ArtinGaloisProofs.SliceMinorEstimates.adelicSliceBasePoint (k := k) N r))).map star = 1 := by
  rw [← archComponent_bar_eq_map_star hcs g, ← ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_map_mul, ArtinGaloisProofs.SliceMinorEstimates.s0_bar g h2, ArtinGaloisProofs.SliceMinorEstimates.s0_sq h2,
    ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_map_one]

theorem archComponent_slicePoint (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {N r : ℕ} (hr : r ≤ N) (w : InfinitePlace k) (a : RamanujanSelberg.G k r)
    (b : SliceIntegrationDomain g N r) :
    cI w (sP g N r a b) = (ArtinGaloisProofs.SliceMinorEstimates.blk (cI w a) * cI w (uu g N r b))⁻¹ *
      cI w (GlobalChoices.un (ArtinGaloisProofs.SliceMinorEstimates.adelicSliceBasePoint (k := k) N r)) *
      (ArtinGaloisProofs.SliceMinorEstimates.blk (cI w a) * cI w (uu g N r b)).map star := by
  have e : cI w (mm N a * uu g N r b) = ArtinGaloisProofs.SliceMinorEstimates.blk (cI w a) * cI w (uu g N r b) := by
    rw [ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_map_mul, archComponent_blockEmbedding hr]
  show cI w ((mm N a * uu g N r b)⁻¹ * _ * g.bar (mm N a * uu g N r b)) = _
  rw [ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_map_mul, ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_map_mul, ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_map_inv,
    archComponent_bar_eq_map_star hcs g, e]

theorem hq_blk_mul_eq_norm_det_sq_rpow {N r : ℕ} (hr : r ≤ N) (p : ℝ) (w : InfinitePlace k) (a : RamanujanSelberg.G k r) (g : GlobalChoices k) (b : SliceIntegrationDomain g N r) :
    hq p (ArtinGaloisProofs.SliceMinorEstimates.blk (cI w a) * cI w (uu g N r b)) = (((‖(cI w a).det‖ ^ 2) ^ p : ℝ) : ℂ) := by
  unfold hq
  rw [Matrix.det_mul, det_archComponent_unipotent, mul_one, ArtinGaloisProofs.SliceMinorEstimates.det_blk hr, Complex.normSq_eq_norm_sq]

theorem wordLettersAt_eq {r : ℕ} (d : List (LieAlgebraBasisIndex k r)) (w : InfinitePlace k) :
    wordLettersAt d w = (d.filter fun y => decide (y.1 = w)).map fun y => ElementaryBasisMatrix y.2 := by
  induction d with
  | nil => rfl
  | cons a d ih =>
    show (if a.1 = w then LieAlgebraBasisIndex.X a :: wordLettersAt d w else wordLettersAt d w) = _
    rw [List.filter_cons]
    by_cases h : a.1 = w
    · rw [if_pos h, if_pos (by simpa using h), ih]; rfl
    · rw [if_neg h, if_neg (by simpa using h), ih]

theorem len_filter {r : ℕ} (d : List (LieAlgebraBasisIndex k r)) :
    ∑ w : InfinitePlace k, (d.filter fun y => decide (y.1 = w)).length = d.length := by
  induction d with
  | nil => simp
  | cons a d ih =>
    simp only [List.filter_cons, List.length_cons]
    have e : ∀ w : InfinitePlace k, (if decide (a.1 = w) = true then (a :: d.filter fun y => decide (y.1 = w))
        else d.filter fun y => decide (y.1 = w)).length =
        (d.filter fun y => decide (y.1 = w)).length + if a.1 = w then 1 else 0 := by
      intro w; by_cases h : a.1 = w <;> simp [h]
    simp only [e, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end ArtinGaloisProofs.BlockRightDerivatives
