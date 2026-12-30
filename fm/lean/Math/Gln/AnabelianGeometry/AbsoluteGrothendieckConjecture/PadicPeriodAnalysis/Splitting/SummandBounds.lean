import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.BoundedOperators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries Filter Topology

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

section piece

variable (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr : 0 < r)
  (M : Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C'))

theorem mat_sec_mem (hM : ∀ a b, M a b ∈ tateAlgebraEqualRadius C' g r) (heM : B.e r * M = M)
    {w : Fin B.n → MvPowerSeries (Fin g) C'}
    (hw : w ∈ idempotentBundleSections (B.e r) r) : M.mulVec w ∈ idempotentBundleSections (B.e r) r :=
  ⟨mulVec_mem_tateAlgebraEqualRadius hM hw.1, by rw [Matrix.mulVec_mulVec, heM]⟩

def matrixSectionOperator (hM : ∀ a b, M a b ∈ tateAlgebraEqualRadius C' g r) (heM : B.e r * M = M) :
    bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr :=
  LinearMap.mkContinuous
    { toFun := fun w => normedSections.mk hr (M.mulVec w.vec) (mat_sec_mem B M hM heM w.vec_mem)
      map_add' := fun v w => normedSections.ext (by
        simp only [normedSections.vec_mk, normedSections.vec_add, Matrix.mulVec_add])
      map_smul' := fun a w => normedSections.ext (by
        simp only [normedSections.vec_mk, normedSections.vec_smul, RingHom.id_apply, Matrix.mulVec_smul]) }
    (Classical.choose (exists_bound_polyradiusGaussNorm_entry r M))
    (fun w => vnorm_mulVec_le hr hM (Classical.choose_spec (exists_bound_polyradiusGaussNorm_entry r M)).1
      (Classical.choose_spec (exists_bound_polyradiusGaussNorm_entry r M)).2 w.vec_tate)

theorem matrixSectionOperator_vec (hM : ∀ a b, M a b ∈ tateAlgebraEqualRadius C' g r) (heM : B.e r * M = M)
    (w : bundleSectionSpace B hr) :
    (matrixSectionOperator B hr M hM heM w).vec = M.mulVec w.vec := rfl

end piece

theorem piece_unif [CompleteSpace C'] (B : polydiscConnectionBundle p C' g act d) (hp : 0 < p) {r : ℝ}
    (hrad : r ∈ admissibleNormRadii C' p) (hd : derivationBoundAtRadius d r) (x : C')
    (M : Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C'))
    (hM : ∀ a b, M a b ∈ tateAlgebraEqualRadius C' g r) (heM : B.e r * M = M) (hMM : M * M = M)
    (hgr : ∀ w ∈ idempotentBundleSections (B.e r) r, M.mulVec w = w → w ∈ sectionsOfGrowthLe B x p r)
    (lam : C') (hlam : (p : ℝ) < ‖lam‖) :
    ∃ C : ℝ, ∀ k : ℕ, ∀ w ∈ idempotentBundleSections (B.e r) r,
      vectorGaussNorm r ((shiftedConnection B x)^[k] (M.mulVec w)) ≤ C * ‖lam‖ ^ k * vectorGaussNorm r w := by
  have hr := pos_of_mem_admissibleNormRadii hp hrad
  have : CompleteSpace (bundleSectionSpace B hr) := bundleSectionSpace_complete B hr
  have hlam0 : 0 < ‖lam‖ := lt_of_le_of_lt (Nat.cast_nonneg p) hlam
  set T := shiftedConnectionOperator B hr hrad hd x with hT
  set EL := matrixSectionOperator B hr M hM heM with hEL
  let gk : ℕ → (bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr) := fun k => (lam⁻¹) ^ k • (T ^ k * EL)
  have hpt : ∀ W : bundleSectionSpace B hr, ∃ C, ∀ k, ‖gk k W‖ ≤ C := by
    intro W
    have hmem : (EL W).vec ∈ sectionsOfGrowthLe B x p r := by
      refine hgr _ (EL W).vec_mem ?_
      show M.mulVec (M.mulVec W.vec) = M.mulVec W.vec
      rw [Matrix.mulVec_mulVec, hMM]
    obtain ⟨K, hK⟩ := (sectionsOfGrowthLe_iff B hr hrad hd x p (EL W)).1 hmem ‖lam‖ hlam
    refine ⟨K, fun k => ?_⟩
    simp only [gk, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, norm_smul,
      norm_pow, norm_inv]
    calc (‖lam‖⁻¹) ^ k * ‖(T ^ k) (EL W)‖ ≤ (‖lam‖⁻¹) ^ k * (K * ‖lam‖ ^ k) :=
          mul_le_mul_of_nonneg_left (hK k) (by positivity)
      _ = K := by
          rw [mul_comm K, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlam0.ne', one_pow, one_mul]
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine ⟨C, fun k w hw => ?_⟩
  set W : bundleSectionSpace B hr := normedSections.mk hr w hw with hWdef
  have h1 : ‖gk k W‖ ≤ C * ‖W‖ :=
    ((gk k).le_opNorm W).trans (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _))
  have h2 : ‖(T ^ k) (EL W)‖ = ‖lam‖ ^ k * ‖gk k W‖ := by
    simp only [gk, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, norm_smul,
      norm_pow, norm_inv]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam0.ne', one_pow, one_mul]
  have h3 : ((T ^ k) (EL W)).vec = (shiftedConnection B x)^[k] (M.mulVec w) :=
    shiftedConnectionOperator_pow_vec B hr hrad hd x k (EL W)
  calc vectorGaussNorm r ((shiftedConnection B x)^[k] (M.mulVec w)) = ‖(T ^ k) (EL W)‖ := by
        rw [normedSections.norm_def, h3]
    _ = ‖lam‖ ^ k * ‖gk k W‖ := h2
    _ ≤ ‖lam‖ ^ k * (C * ‖W‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C * ‖lam‖ ^ k * vectorGaussNorm r w := by
        show ‖lam‖ ^ k * (C * vectorGaussNorm r w) = _
        ring

theorem norm_aeval_apply_le_discGaussNorm_mul [CompleteSpace C'] (B : polydiscConnectionBundle p C' g act d) (hp : 0 < p) {r : ℝ}
    (hr : 0 < r) (hrad : r ∈ admissibleNormRadii C' p) (hd : derivationBoundAtRadius d r) (x : C')
    (M : Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C'))
    (hM : ∀ a b, M a b ∈ tateAlgebraEqualRadius C' g r) (heM : B.e r * M = M) (hMM : M * M = M)
    (hgr : ∀ w ∈ idempotentBundleSections (B.e r) r, M.mulVec w = w → w ∈ sectionsOfGrowthLe B x p r)
    (lam : C') (hlam : (p : ℝ) < ‖lam‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Polynomial C') (W : bundleSectionSpace B hr),
      ‖(Polynomial.aeval (connectionContinuousLinearMap B hr hrad hd) P) (matrixSectionOperator B hr M hM heM W)‖ ≤
        C * AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm x ‖lam‖ P * ‖W‖ := by
  obtain ⟨C, hC⟩ := piece_unif B hp hrad hd x M hM heM hMM hgr lam hlam
  refine ⟨max C 0, le_max_right _ _, fun P W => ?_⟩
  have hlam0 : 0 ≤ ‖lam‖ := norm_nonneg _
  set T := shiftedConnectionOperator B hr hrad hd x with hT
  set EL := matrixSectionOperator B hr M hM heM with hEL
  have hna : connectionContinuousLinearMap B hr hrad hd = T + algebraMap C' (bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr) x := by
    rw [hT, shiftedConnectionOperator, Algebra.algebraMap_eq_smul_one]
    abel
  have hPQ : Polynomial.aeval (connectionContinuousLinearMap B hr hrad hd) P =
      Polynomial.aeval T (P.comp (Polynomial.X + Polynomial.C x)) := by
    rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C, ← hna]
  set Q := P.comp (Polynomial.X + Polynomial.C x) with hQ
  have hg0 : 0 ≤ AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm x ‖lam‖ P :=
    Polynomial.gaussNorm_nonneg _ _ hlam0
  let ev : (bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr) →+ bundleSectionSpace B hr :=
    { toFun := fun U => U (EL W), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hev : ∀ U, ev U = U (EL W) := fun _ => rfl
  rw [hPQ, Polynomial.aeval_eq_sum_range, ← hev, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (mul_nonneg (le_max_right _ _) hg0) (norm_nonneg _)) fun i _ => ?_
  rw [hev, ContinuousLinearMap.smul_apply, norm_smul]
  have hTi : ‖(T ^ i) (EL W)‖ ≤ C * ‖lam‖ ^ i * ‖W‖ := by
    have h3 : ((T ^ i) (EL W)).vec = (shiftedConnection B x)^[i] (M.mulVec W.vec) :=
      shiftedConnectionOperator_pow_vec B hr hrad hd x i (EL W)
    rw [normedSections.norm_def, h3, normedSections.norm_def]
    exact hC i W.vec W.vec_mem
  have hgi : ‖Q.coeff i‖ * ‖lam‖ ^ i ≤ AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm x ‖lam‖ P :=
    Polynomial.le_gaussNorm (NormedField.toAbsoluteValue C') Q hlam0 i
  calc ‖Q.coeff i‖ * ‖(T ^ i) (EL W)‖ ≤ ‖Q.coeff i‖ * (max C 0 * ‖lam‖ ^ i * ‖W‖) :=
        mul_le_mul_of_nonneg_left (hTi.trans (by gcongr <;> exact le_max_left _ _)) (norm_nonneg _)
    _ = max C 0 * (‖Q.coeff i‖ * ‖lam‖ ^ i) * ‖W‖ := by ring
    _ ≤ max C 0 * AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm x ‖lam‖ P * ‖W‖ := by gcongr <;> exact le_max_right _ _

theorem vec_aeval_eq_polynomialOperatorApply (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr : 0 < r)
    (hrad : r ∈ admissibleNormRadii C' p) (hd : derivationBoundAtRadius d r) (P : Polynomial C') (W : bundleSectionSpace B hr) :
    ((Polynomial.aeval (connectionContinuousLinearMap B hr hrad hd) P) W).vec = polynomialOperatorApplyVector P B.na W.vec := by
  let ev : (bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr) →+ bundleSectionSpace B hr :=
    { toFun := fun U => U W, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hev : ∀ U, ev U = U W := fun _ => rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, ← hev, map_sum,
    normedSections.vec_sum, polynomialOperatorApplyVector, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hev, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    ContinuousLinearMap.smul_apply, normedSections.vec_smul, connectionContinuousLinearMap_pow_vec, Csmul_eq]
  rfl

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
