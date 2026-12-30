import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Decompletion.Construction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Decompletion.ZeroBlock
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Decompletion.GramMatrix

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

omit [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] in
theorem matrixSupNorm_zero_tilt {J : Type} : matrixSupNorm (0 : J → J → Cb) = 0 :=
  le_antisymm (matrixSupNorm_le_of_forall_le le_rfl fun i j => by simp) (matrixSupNorm_nonneg _)

omit [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] in
theorem smul_infiniteIdentityMatrix_tilt {J : Type} (σ : baseGaloisGroup p) :
    (fun i j => σ • (infiniteIdentityMatrix : J → J → Cb) i j) = infiniteIdentityMatrix :=
  tiltEntrywiseSmul_one σ

omit [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] in
theorem isIntegralContinuousCocycle_identity (H1 : Subgroup (baseGaloisGroup p)) :
    isIntegralContinuousCocycle p H1 (fun _ => (infiniteIdentityMatrix : Unit → Unit → Cb)) := by
  refine ⟨fun σ _ => ⟨isMat_one, fun i j => by
      show ‖(infiniteIdentityMatrix : Unit → Unit → Cb) i j‖ ≤ 1
      unfold infiniteIdentityMatrix; split_ifs <;> simp⟩,
    fun σ _ τ _ => ?_, ?_⟩
  · rw [smul_infiniteIdentityMatrix_tilt, infiniteIdentityMatrix_tsumMatrixMul]
  · simp only [sub_self, matrixSupNorm_zero_tilt]
    exact tendsto_const_nhds

theorem ln_lin (hp3 : 3 ≤ p) (TD : CyclotomicTiltData p Cb) (hEm : normFieldLevelProps p TD)
    (hT23 : TiltTateSenConditions p TD) (descentField2 : gammaActionOnNormField p TD) (hit : charPIterateSubOne p) :
    tiltDecompletionProductBasis p TD := by
  intro I _ H1 U B B' d e ep m u γ _hH1 hU hU4 hB hB' hBB' hB'B hB3 hfix he0 he hep0 hep hcrd
    hγ hm hu hχ hγe
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hU' := hU
  obtain ⟨hUa, -, -⟩ := hU'
  have hγk : ∀ k : ℕ, γ ^ (p ^ k) ∈ H1 := fun k => H1.pow_mem hγ _
  obtain ⟨g, X, hg, hX, -, hX1, hW, hW1, hgW, -, hgf, hgd⟩ :=
    tilt_decompletion_product_basis_construction hp3 TD hEm hT23 descentField2 hit H1 U hU hU4 B B' hB hB' hBB' hB'B hB3 hfix e ep m u γ
      he hep0 hep hcrd hγ hm hu hχ hγe
  obtain ⟨B2, B2', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    productBasisMatrix_zero_block TD H1 U (fun σ h => (hUa σ h).1) γ hγk B hB hB3 e he0 g X hg hX hX1 hW hW1
      hgW hgf hgd
  have h0 : matrixSupNorm ((infiniteIdentityMatrix : Unit → Unit → Cb) - infiniteIdentityMatrix) = 0 := by
    rw [sub_self, matrixSupNorm_zero_tilt]
  have h1m : tsumMatrixMul (infiniteIdentityMatrix : Unit → Unit → Cb) infiniteIdentityMatrix = infiniteIdentityMatrix := infiniteIdentityMatrix_tsumMatrixMul _
  obtain ⟨g1, X1, hg1, hX1m, hX1E, hyp339, -, -, hg1W, hg11, hg1f, hg1d⟩ :=
    tilt_decompletion_product_basis_construction hp3 TD hEm hT23 descentField2 hit H1 (fun _ => (infiniteIdentityMatrix : Unit → Unit → Cb))
      (isIntegralContinuousCocycle_identity H1) (fun σ _ => by rw [h0]; positivity) infiniteIdentityMatrix infiniteIdentityMatrix
      isMat_one isMat_one h1m h1m (by rw [h0]; positivity)
      (fun τ _ => by rw [smul_infiniteIdentityMatrix_tilt, h1m]) e ep m u γ he hep0 hep hcrd hγ hm hu hχ hγe
  have hD1 : blockDiagonalOf (n := d) (infiniteIdentityMatrix : Unit → Unit → Cb) = infiniteIdentityMatrix := blockDiagonalOf_one
  have hg1f' : ∀ τ ∈ H1 ⊓ cyclotomicCharKer p, tiltEntrywiseSmul p τ g1 = g1 := fun τ hτ => by
    have := hg1f τ hτ
    rwa [hD1, infiniteIdentityMatrix_tsumMatrixMul] at this
  have hg1d' : ∀ k : ℕ, matrixSupNorm (tiltEntrywiseSmul p (γ ^ (p ^ k)) g1 - g1) ≤
      (p : ℝ) ^ (-((p : ℝ) ^ k)) := fun k => by
    have := hg1d k
    rwa [hD1, infiniteIdentityMatrix_tsumMatrixMul] at this
  let P : Fin (d + 1) → Fin (d + 1) → Cb := fun a i => ((infiniteIdentityMatrix : Fin (d + 1) × Unit →
    Fin (d + 1) × Unit → Cb) + X1) (a, ()) (i, ())
  refine ⟨B2, B2', fun i => g1 (0, ()) (i, ()), h1, h2, h3, h4, h5, h6, h7, h8, fun i => ⟨?_, ?_⟩,
    fun Q hQ => ?_, fun k i => ?_⟩
  · exact (norm_entry_le_matrixSupNorm hg1 _ _).trans hg11
  · intro τ hτ
    exact congrFun (congrFun (hg1f' τ hτ) (0, ())) (i, ())
  · refine norm_det_traceGram_eq_of_basis_change p e (fun i => g1 (0, ()) (i, ())) P Q (fun q hq a i => ?_)
      (fun a i => ?_) (fun i => ?_)
    · have hq0 := hQ q hq
      simp only [P, Pi.add_apply]
      rw [smul_add, hX1E _ _ q hq0]
      congr 1
      unfold infiniteIdentityMatrix; split_ifs
      · exact smul_one q
      · exact smul_zero q
    · have hx := (norm_entry_le_matrixSupNorm hX1m (a, ()) (i, ())).trans_lt hyp339
      have e1 : P a i - (if a = i then 1 else 0) = X1 (a, ()) (i, ()) := by
        simp only [P, Pi.add_apply]
        unfold infiniteIdentityMatrix
        by_cases h : a = i <;> simp [h]
      rw [e1]; exact hx
    · rw [hg1W]
      show ∑' r, productBasisMatrix e infiniteIdentityMatrix (0, ()) r * _ = _
      rw [tsum_fintype, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [productBasisMatrix, P, infiniteIdentityMatrix]
  · have hx := (norm_entry_le_matrixSupNorm
      (tiltEntrywiseSmul_isMat TD _ hg1 |> fun h => by
        rw [sub_eq_add_neg]; exact isMat_add h (isMat_neg hg1))
      (0, ()) (i, ())).trans (hg1d' k)
    simpa [tiltEntrywiseSmul] using hx

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
