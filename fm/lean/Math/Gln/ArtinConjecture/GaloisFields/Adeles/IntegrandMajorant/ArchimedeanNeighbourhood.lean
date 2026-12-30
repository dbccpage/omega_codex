import Gln.ArtinConjecture.GaloisFields.Statements.IntegrandMajorant.Statement
import Gln.ArtinConjecture.GaloisFields.Adeles.IntegrandMajorant.ComplexPlaceCoordinates
import Gln.ArtinConjecture.GaloisFields.Adeles.IntegrandMajorant.PolynomialBoundsAtPlace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.ArchimedeanDecay
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.RepresentativeCount
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.NeighbourhoodMajorant
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSquareIntegrability.NonvanishingPoint
import Gln.ArtinConjecture.GaloisFields.Adeles.DeterminantTopology.CornerEmbedding
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MajorantArchimedeanBound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.SD
open ArtinGaloisProofs.ThetaRegularity (arE archimedeanCoordinateHom)
open ArtinGaloisProofs.ArchimedeanLieRegularity (archComponent_eq_map_archimedeanCoordinateHom archComponent_map_mul archComponent_map_one archComponent_map_inv)
open ArtinGaloisProofs.SliceL2Bound (blockSwapMatrix_apply₃ blockSwapMatrix_mul_self₂ sg blockSwapIndex_lt)

variable {k : Fld} [NumberField k] [IsCMField k]

theorem archimedeanCoordinateHom_apply (w : InfinitePlace k) (x : RamanujanSelberg.Ad k) : archimedeanCoordinateHom w x = arE w (x.1 w) := rfl

theorem norm_archimedeanCoordinateHom (w : InfinitePlace k) (x : RamanujanSelberg.Ad k) : ‖archimedeanCoordinateHom w x‖ = ‖x.1 w‖ :=
  (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _) (x.1 w)

theorem infiniteComponent_unit_eq_map (w : InfinitePlace k) {N : ℕ} {M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)} (h : IsUnit M) :
    cI w (GlobalChoices.un M) = M.map (archimedeanCoordinateHom w) := by
  rw [archComponent_eq_map_archimedeanCoordinateHom]
  unfold GlobalChoices.un
  rw [dif_pos h]
  rfl

theorem star_Am (hstd : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w : InfinitePlace k) (y : AntiInvariantAdeles g.c) :
    star (archimedeanCoordinateHom w y.1) = -archimedeanCoordinateHom w y.1 := by
  have hy : g.c y.1 = -y.1 := by
    have hall : ∀ z ∈ AntiInvariantAdeles g.c, g.c z = -z := by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem z hz => exact hz
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, ha, hb, neg_add]
      | neg a _ ha => rw [map_neg, ha]
    exact hall y.1 y.2
  rw [← map_neg (archimedeanCoordinateHom w), ← hy]
  exact (ArtinGaloisProofs.ArchimedeanLieRegularity.c_inf g.c g.hc.1 g.hc.2 (ArtinGaloisProofs.ArchimedeanLieRegularity.hc0_of hstd g.c g.hc) w y.1).symm

def complexCornerMatrix (N : ℕ) {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  of fun i j => if h : i.val < r ∧ j.val < r then A ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0

theorem complexCornerMatrix_mul_apply {N r : ℕ} (h : 2 * r ≤ N) (A : Matrix (Fin r) (Fin r) ℂ) (U : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (complexCornerMatrix N A * U) i j = if hi : i.val < r then ∑ c, A ⟨i, hi⟩ c * U (pc h c) j else U i j := by
  rw [Matrix.mul_apply]
  split_ifs with hi
  · symm
    refine Fintype.sum_of_injective (pc h) (fun x y e => Fin.ext (congrArg Fin.val e :)) _ _ ?_ ?_
    · intro l hl
      have hlr : ¬ l.val < r := fun hh => hl ⟨⟨l.val, hh⟩, rfl⟩
      have hil : i ≠ l := fun e => hlr (e ▸ hi)
      simp [complexCornerMatrix, hlr, hil]
    · intro c
      simp [complexCornerMatrix, hi, pc]
  · rw [Finset.sum_eq_single i]
    · simp [complexCornerMatrix, hi]
    · intro l _ hl; simp [complexCornerMatrix, hi, Ne.symm hl]
    · simp

theorem pl1 (hstd : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {N r : ℕ} (h : 2 * r ≤ N) (hN : 0 < N) (a : RamanujanSelberg.G k r) (b : SliceIntegrationDomain g N r)
    (w : InfinitePlace k) :
    ComplexPlaceRelations N r h (cI w a) (cI w (uu g N r b)) (cI w (sP g N r a b)) ∧ 1 ≤ ArtinGalois.KA.entrywiseNorm (cI w (sP g N r a b)) := by
  set U := cI w (uu g N r b) with hU
  set A := cI w a with hA
  set S := cI w (sP g N r a b) with hS
  have hum : IsUnit (ArtinGaloisProofs.CornerEmbeddingContinuity.um g N r b) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (by rw [ArtinGaloisProofs.CornerEmbeddingContinuity.unimodular_det_eq_one]; exact isUnit_one)
  have hUv : U = (ArtinGaloisProofs.CornerEmbeddingContinuity.um g N r b).map (archimedeanCoordinateHom w) := infiniteComponent_unit_eq_map w hum
  have hcor : IsUnit (ArtinGaloisProofs.CornerEmbeddingContinuity.cor N a.val) := by
    refine ⟨⟨ArtinGaloisProofs.CornerEmbeddingContinuity.cor N a.val, ArtinGaloisProofs.CornerEmbeddingContinuity.cor N (a⁻¹).val, ?_, ?_⟩, rfl⟩ <;>
      rw [ArtinGaloisProofs.CornerEmbeddingContinuity.cor_mul (show r ≤ N by omega)]
    · rw [Units.mul_inv, ArtinGaloisProofs.CornerEmbeddingContinuity.cor_one]
    · rw [Units.inv_mul, ArtinGaloisProofs.CornerEmbeddingContinuity.cor_one]
  have hmv : cI w (mm N a) = complexCornerMatrix N A := by
    rw [show mm N a = GlobalChoices.un (ArtinGaloisProofs.CornerEmbeddingContinuity.cor N a.val) from rfl, infiniteComponent_unit_eq_map w hcor]
    ext i j
    simp only [ArtinGaloisProofs.CornerEmbeddingContinuity.cor, complexCornerMatrix, Matrix.map_apply, of_apply]
    split_ifs
    · rfl
    · exact map_one _
    · exact map_zero _
  let S₀ : Matrix (Fin N) (Fin N) ℂ := of fun i j => if j.val = sg N r i.val then 1 else 0
  have hS₀ : S₀ = blockSwapMatrix N r := by ext i j; rw [blockSwapMatrix_apply₃ h]; rfl
  have h00 : (blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k)) * (blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k)) = 1 := by
    rw [← Matrix.map_mul, blockSwapMatrix_mul_self₂ h, Matrix.map_one _ (map_zero _) (map_one _)]
  have h0u : IsUnit ((blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k))) := ⟨⟨_, _, h00, h00⟩, rfl⟩
  have h0v : cI w (GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k)))) = S₀ := by
    rw [infiniteComponent_unit_eq_map w h0u]
    ext i j
    simp only [Matrix.map_apply, blockSwapMatrix_apply₃ h, S₀, of_apply]
    split_ifs <;> simp
  set x := complexCornerMatrix N A * U with hxdef
  have hx : x * S = S₀ * x.map star := by
    have e : cI w (mm N a * uu g N r b) = x := by rw [archComponent_map_mul, hmv]
    have e2 : mm N a * uu g N r b * sP g N r a b =
        GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k))) * g.bar (mm N a * uu g N r b) := by
      unfold sP GlobalChoices.act; group
    have e3 := congrArg (cI w) e2
    rw [archComponent_map_mul w (mm N a * uu g N r b), archComponent_map_mul w (GlobalChoices.un _), h0v, ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_bar_eq_map_star hstd g w, e] at e3
    exact e3
  have hrow : ∀ i j, (S₀ * x.map star) i j = star (x ⟨sg N r i.val, blockSwapIndex_lt h i.2⟩ j) := fun i j => by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨sg N r i.val, blockSwapIndex_lt h i.2⟩]
    · simp [S₀]
    · intro l _ hl
      have : ¬ l.val = sg N r i.val := fun e => hl (Fin.ext e)
      simp [S₀, this]
    · simp
  have hdiag : ∀ i, U i i = 1 := fun i => by simp [hUv, ArtinGaloisProofs.CornerEmbeddingContinuity.um]
  have hzero : ∀ i j, i ≠ j → ¬ (i < j ∧ r ≤ j.val ∧ i.val < N - r) → U i j = 0 := by
    intro i j hij hc
    simp only [hUv, Matrix.map_apply, ArtinGaloisProofs.CornerEmbeddingContinuity.um, of_apply, if_neg hij]
    rw [dif_neg (fun hh => hc ⟨hh.1, by omega, by omega⟩), map_zero]
  refine ⟨⟨hdiag, hzero, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij hi hj
    simp only [hUv, Matrix.map_apply, ArtinGaloisProofs.CornerEmbeddingContinuity.um, of_apply, if_neg hij.ne]
    rw [Fin.lt_def] at hij
    rw [dif_pos ⟨Fin.lt_def.2 hij, by omega, by omega⟩, dif_pos ⟨hi, hj⟩]
    exact star_Am hstd g w _
  · intro i j hi hi'
    have e := congrFun (congrFun hx i) j
    have hsg : (⟨sg N r i.val, blockSwapIndex_lt h i.2⟩ : Fin N) = i := Fin.ext (by simp only [sg]; split_ifs <;> omega)
    rw [hrow, hsg, Matrix.mul_apply] at e
    simp only [hxdef, complexCornerMatrix_mul_apply h, dif_neg (not_lt.2 hi)] at e
    exact e.symm
  · intro p j
    have e := congrFun (congrFun hx (pt h p)) j
    have hsg : (⟨sg N r (pt h p).val, blockSwapIndex_lt h (pt h p).2⟩ : Fin N) = pc h p :=
      Fin.ext (by
        have := p.2
        show sg N r (p.val + (N - r)) = p.val
        unfold sg
        rw [if_neg (by omega), if_pos (by omega)]
        omega)
    have hnr : ¬ (pt h p).val < r := by simp only [pt]; omega
    rw [hrow, hsg, Matrix.mul_apply, Finset.sum_eq_single (pt h p)] at e
    · simp only [hxdef, complexCornerMatrix_mul_apply h, dif_neg hnr, hdiag, one_mul] at e
      rw [e, dif_pos (show (pc h p).val < r from p.2), star_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [star_mul']; rfl
    · intro l _ hl
      simp only [hxdef, complexCornerMatrix_mul_apply h, dif_neg hnr]
      rw [hzero _ _ (Ne.symm hl) (by simp only [pt]; omega), zero_mul]
    · simp
  · have : A * cI w a⁻¹ = 1 := by rw [hA, ← archComponent_map_mul, mul_inv_cancel, archComponent_map_one]
    exact (Matrix.isUnit_det_of_right_inverse this).ne_zero
  · refine ArtinGaloisProofs.ThetaRegularity.one_le_mnorm_of_mul_map_star_eq_one hN S ?_
    have hxu : x * cI w (mm N a * uu g N r b)⁻¹ = 1 := by
      rw [show x = cI w (mm N a * uu g N r b) by rw [archComponent_map_mul, hmv], ← archComponent_map_mul, mul_inv_cancel, archComponent_map_one]
    have hinv := mul_eq_one_comm.1 hxu
    have hconj : x.map star * S.map star = S₀ * x := by
      have e := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M.map (starRingEnd ℂ)) hx
      simp only [Matrix.map_mul] at e
      refine Eq.trans e ?_
      congr 1
      · ext i j; simp only [S₀, Matrix.map_apply, of_apply]; split_ifs <;> simp
      · ext i j; simp
    have h2 : x * (S * S.map star) = x := by
      rw [← Matrix.mul_assoc, hx, Matrix.mul_assoc, hconj, ← Matrix.mul_assoc, hS₀, blockSwapMatrix_mul_self₂ h, Matrix.one_mul]
    have h3 := congrArg (fun M => cI w (mm N a * uu g N r b)⁻¹ * M) h2
    rw [← Matrix.mul_assoc, hinv, Matrix.one_mul] at h3
    exact h3

section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
theorem exp_line_cont {r : ℕ} (X : Matrix (Fin r) (Fin r) ℂ) : Continuous fun s : ℝ => NormedSpace.exp ((s : ℂ) • X) :=
  NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
end

theorem exists_A (r : ℕ) : ∃ A : ℝ, (r : ℝ) < A ∧ 1 ≤ A ∧ ∀ (x : LieAlgebraBasisIndex k r) (s : ℝ), |s| ≤ 1 →
    ArtinGalois.KA.entrywiseNorm (NormedSpace.exp ((s : ℂ) • x.X)) < A := by
  have hb : ∀ x : LieAlgebraBasisIndex k r, ∃ B : ℝ, ∀ s ∈ Set.Icc (-1 : ℝ) 1, ArtinGalois.KA.entrywiseNorm (NormedSpace.exp ((s : ℂ) • x.X)) ≤ B := by
    intro x
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
      ((ArtinGaloisProofs.SliceDerivativeRegularity.continuous_matrixNorm₂ (r := r)).comp (exp_line_cont x.X)).continuousOn (K := Set.Icc (-1 : ℝ) 1)
    exact ⟨B, fun s hs => hB ⟨s, hs, rfl⟩⟩
  choose B hB using hb
  refine ⟨r + 1 + ∑ x, |B x|, ?_, ?_, fun x s hs => ?_⟩
  · have := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => abs_nonneg (B x); linarith
  · have := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => abs_nonneg (B x)
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  · have h1 := hB x s (abs_le.1 hs)
    have h2 := Finset.single_le_sum (f := fun x => |B x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    linarith [le_abs_self (B x), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]

theorem exists_V (r : ℕ) : ∃ A : ℝ, 1 ≤ A ∧ ∀ a : RamanujanSelberg.G k r, ∃ V ∈ 𝓝 a,
    (∀ (x : LieAlgebraBasisIndex k r) (s : ℝ), |s| ≤ 1 → eT a x s ∈ V) ∧
    ∀ a' ∈ V, ∀ w, ArtinGalois.KA.entrywiseNorm (cI w (a'⁻¹ * a)) ≤ A ∧ ArtinGalois.KA.entrywiseNorm (cI w (a'⁻¹ * a)⁻¹) ≤ A := by
  obtain ⟨A, hrA, hA, hexp⟩ := exists_A (k := k) r
  refine ⟨A, hA, fun a => ⟨⋂ w : InfinitePlace k,
    {a' | ArtinGalois.KA.entrywiseNorm (cI w (a'⁻¹ * a)) < A ∧ ArtinGalois.KA.entrywiseNorm (cI w (a⁻¹ * a')) < A}, ?_, ?_, ?_⟩⟩
  · refine IsOpen.mem_nhds (isOpen_iInter_of_finite fun w => IsOpen.and ?_ ?_) (Set.mem_iInter.2 fun w => ?_)
    · exact isOpen_lt ((ArtinGaloisProofs.SliceDerivativeRegularity.continuous_matrixNorm₂.comp (ArtinGaloisProofs.SliceDerivativeRegularity.complexComponent_continuous w)).comp
        (continuous_inv.mul continuous_const)) continuous_const
    · exact isOpen_lt ((ArtinGaloisProofs.SliceDerivativeRegularity.continuous_matrixNorm₂.comp (ArtinGaloisProofs.SliceDerivativeRegularity.complexComponent_continuous w)).comp
        (continuous_const.mul continuous_id)) continuous_const
    · show ArtinGalois.KA.entrywiseNorm (cI w (a⁻¹ * a)) < A ∧ ArtinGalois.KA.entrywiseNorm (cI w (a⁻¹ * a)) < A
      rw [inv_mul_cancel, archComponent_map_one, ArtinGaloisProofs.SliceDerivativeRegularity.matrixNorm_one]
      exact ⟨hrA, hrA⟩
  · intro x s hs
    refine Set.mem_iInter.2 fun w => ?_
    simp only [Set.mem_setOf_eq, eT]
    constructor
    · rw [_root_.mul_inv_rev, inv_mul_cancel_right, archComponent_map_inv, ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_archInclusion]
      split_ifs
      · rw [IsUnit.unit_spec, ← Matrix.exp_neg, ← neg_smul, ← Complex.ofReal_neg]
        exact hexp x (-s) (by rwa [abs_neg])
      · rw [inv_one, ArtinGaloisProofs.SliceDerivativeRegularity.matrixNorm_one]; exact hrA
    · rw [inv_mul_cancel_left, ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_archInclusion]
      split_ifs
      · exact hexp x s hs
      · rw [ArtinGaloisProofs.SliceDerivativeRegularity.matrixNorm_one]; exact hrA
  · intro a' ha' w
    obtain ⟨h1, h2⟩ := Set.mem_iInter.1 ha' w
    refine ⟨h1.le, ?_⟩
    rw [_root_.mul_inv_rev, inv_inv]; exact h2.le

end ArtinGaloisProofs.MajorantArchimedeanBound
