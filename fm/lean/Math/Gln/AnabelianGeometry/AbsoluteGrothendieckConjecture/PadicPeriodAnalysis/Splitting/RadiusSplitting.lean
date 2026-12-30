import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.BoundedOperators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.GrowthSetModule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.StableLattice
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.PowerBoundedOperators

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}
  (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr : 0 < r) (hrad : r ∈ admissibleNormRadii C' p)
  (hd : derivationBoundAtRadius d r)

theorem subScalar_normalizedConnectionOperator (x la' b : C') (hla : la' ≠ 0) :
    AbsoluteGrothendieck.subScalarContinuousLinearMap (normalizedShiftedConnectionOperator B hr hrad hd x la') b =
      la'⁻¹ • shiftedConnectionOperator B hr hrad hd (x + la' * b) := by
  simp only [AbsoluteGrothendieck.subScalarContinuousLinearMap, normalizedShiftedConnectionOperator, shiftedConnectionOperator, Algebra.algebraMap_eq_smul_one, smul_sub, add_smul,
    smul_smul]
  rw [smul_add, smul_smul, smul_smul, ← mul_assoc, inv_mul_cancel₀ hla, one_mul]
  abel

theorem mem_limsupGrowthLeSubspace_iff_vec_mem (x la' b : C') (hla : la' ≠ 0) (rad : ℝ) (w : bundleSectionSpace B hr) :
    w ∈ AbsoluteGrothendieck.limsupGrowthLeSubspace (normalizedShiftedConnectionOperator B hr hrad hd x la') b rad ↔
      w.vec ∈ sectionsOfGrowthLe B (x + la' * b) (‖la'‖ * rad) r := by
  have hla0 : 0 < ‖la'‖ := norm_pos_iff.mpr hla
  have hpow : ∀ k, ‖((AbsoluteGrothendieck.subScalarContinuousLinearMap (normalizedShiftedConnectionOperator B hr hrad hd x la') b) ^ k) w‖ =
      (‖la'‖⁻¹) ^ k * ‖((shiftedConnectionOperator B hr hrad hd (x + la' * b)) ^ k) w‖ := by
    intro k
    rw [subScalar_normalizedConnectionOperator B hr hrad hd x la' b hla, smul_pow, ContinuousLinearMap.smul_apply, norm_smul,
      norm_pow, norm_inv]
  rw [sectionsOfGrowthLe_iff B hr hrad hd]
  change (∀ s : ℝ, rad < s → ∃ C : ℝ, ∀ n : ℕ,
      ‖((AbsoluteGrothendieck.subScalarContinuousLinearMap (normalizedShiftedConnectionOperator B hr hrad hd x la') b) ^ n) w‖ ≤ C * s ^ n) ↔ _
  constructor
  · intro h s hs
    obtain ⟨C, hC⟩ := h (s / ‖la'‖) (by rw [lt_div_iff₀ hla0]; linarith [mul_comm ‖la'‖ rad])
    refine ⟨C, fun k => ?_⟩
    have h1 := hC k
    rw [hpow, div_pow] at h1
    have h2 : 0 < ‖la'‖ ^ k := pow_pos hla0 k
    rw [inv_pow] at h1
    calc ‖((shiftedConnectionOperator B hr hrad hd (x + la' * b)) ^ k) w‖
        = ‖la'‖ ^ k * ((‖la'‖ ^ k)⁻¹ * ‖((shiftedConnectionOperator B hr hrad hd (x + la' * b)) ^ k) w‖) := by
          field_simp
      _ ≤ ‖la'‖ ^ k * (C * (s ^ k / ‖la'‖ ^ k)) := mul_le_mul_of_nonneg_left h1 h2.le
      _ = C * s ^ k := by field_simp
  · intro h s hs
    obtain ⟨K, hK⟩ := h (‖la'‖ * s) (mul_lt_mul_of_pos_left hs hla0)
    refine ⟨K, fun k => ?_⟩
    rw [hpow]
    have h2 : 0 < ‖la'‖ ^ k := pow_pos hla0 k
    calc (‖la'‖⁻¹) ^ k * ‖((shiftedConnectionOperator B hr hrad hd (x + la' * b)) ^ k) w‖
        ≤ (‖la'‖⁻¹) ^ k * (K * (‖la'‖ * s) ^ k) :=
          mul_le_mul_of_nonneg_left (hK k) (by positivity)
      _ = K * s ^ k := by rw [mul_pow, inv_pow]; field_simp


section Radius

variable [CompleteSpace C'] [IsAlgClosed C']

theorem aeval_normalizedConnectionOperator_vec (x la' : C') (P : Polynomial C') (w : bundleSectionSpace B hr) :
    ((Polynomial.aeval (normalizedShiftedConnectionOperator B hr hrad hd x la') P) w).vec =
      polynomialOperatorApplyVector P (normalizedShiftedConnection B x la') w.vec := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, polynomialOperatorApplyVector,
    Polynomial.sum_def, ContinuousLinearMap.sum_apply, normedSections.vec_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ContinuousLinearMap.smul_apply,
    normedSections.vec_smul, normalizedShiftedConnectionOperator_pow_vec, Csmul_eq]

open Classical in
theorem step_radius (x la' : C') (hla : la' ≠ 0) (P₀ : Polynomial C') (ε' : C')
    (hε : ‖ε'‖ < 1) (hε0 : ε' ≠ 0) (hP : P₀.Monic) (hPc : ∀ i, ‖P₀.coeff i‖ ≤ 1)
    (No : Set (Fin B.n → MvPowerSeries (Fin g) C')) (hNo : No ⊆ idempotentBundleSections (B.e r) r)
    (hb : ∃ K : ℝ, ∀ w ∈ No, vectorGaussNorm r w ≤ K)
    (ho : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ idempotentBundleSections (B.e r) r, vectorGaussNorm r w ≤ δ → w ∈ No)
    (hU : ∀ w ∈ No, normalizedShiftedConnection B x la' w ∈ No)
    (hP0 : ∀ w ∈ No, ∃ w' ∈ No, polynomialOperatorApplyVector P₀ (normalizedShiftedConnection B x la') w =
      (MvPowerSeries.C ε' : MvPowerSeries (Fin g) C') • w')
    (R : Finset C') (hR : AbsoluteGrothendieck.isRootClusterRepresentatives P₀ (AbsoluteGrothendieck.normRootRadius ε' P₀.natDegree) R) :
    DirectSum.IsInternal (fun b : R =>
      AbsoluteGrothendieck.limsupGrowthLeSubspace (normalizedShiftedConnectionOperator B hr hrad hd x la') (b : C') (AbsoluteGrothendieck.normRootRadius ε' P₀.natDegree)) ∧
    (∀ b : C', ∀ w : bundleSectionSpace B hr,
      w ∈ AbsoluteGrothendieck.limsupGrowthLeSubspace (normalizedShiftedConnectionOperator B hr hrad hd x la') b (AbsoluteGrothendieck.normRootRadius ε' P₀.natDegree) ↔
        w.vec ∈ sectionsOfGrowthLe B (x + la' * b) (‖la'‖ * AbsoluteGrothendieck.normRootRadius ε' P₀.natDegree) r) := by
  classical
  have : CompleteSpace (bundleSectionSpace B hr) := bundleSectionSpace_complete B hr
  set U := normalizedShiftedConnectionOperator B hr hrad hd x la' with hUdef
  set V : bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr := ε'⁻¹ • Polynomial.aeval U P₀ with hVdef
  have hUV : U * V = V * U := by
    have h := congrArg (Polynomial.aeval U) (mul_comm Polynomial.X P₀)
    simp only [map_mul, Polynomial.aeval_X] at h
    rw [hVdef, mul_smul_comm, smul_mul_assoc, h]
  have hPU : Polynomial.aeval U P₀ = ε' • V := by
    rw [hVdef, smul_smul, mul_inv_cancel₀ hε0, one_smul]
  let No' : Set (bundleSectionSpace B hr) := {w | w.vec ∈ No}
  have hU' : ∀ w ∈ No', U w ∈ No' := by
    intro w hw
    show (U w).vec ∈ No
    rw [hUdef, normalizedShiftedConnectionOperator_vec]; exact hU _ hw
  have hV' : ∀ w ∈ No', V w ∈ No' := by
    intro w hw
    obtain ⟨w', hw', hw'eq⟩ := hP0 _ hw
    show (V w).vec ∈ No
    rw [hVdef, ContinuousLinearMap.smul_apply, normedSections.vec_smul, aeval_normalizedConnectionOperator_vec, hw'eq,
      Csmul_eq, smul_smul, inv_mul_cancel₀ hε0, one_smul]
    exact hw'
  have hb' : ∃ Kb : ℝ, ∀ w ∈ No', ‖w‖ ≤ Kb := by
    obtain ⟨K, hK⟩ := hb
    exact ⟨K, fun w hw => by rw [normedSections.norm_def]; exact hK _ hw⟩
  have ho' : ∃ δ : ℝ, 0 < δ ∧ ∀ w : bundleSectionSpace B hr, ‖w‖ ≤ δ → w ∈ No' := by
    obtain ⟨δ, hδ, hδN⟩ := ho
    exact ⟨δ, hδ, fun w hw => hδN _ w.vec_mem (by rwa [normedSections.norm_def] at hw)⟩
  have hpb := norm_pow_pow_apply_le_of_stable_lattice U V No' hU' hV' hb' ho'
  have hA := powerBoundedRenormingStep_thm C' (bundleSectionSpace B hr) U V P₀ ε' hUV hpb hP hPc hε hPU R hR
  exact ⟨hA.1, fun b w => mem_limsupGrowthLeSubspace_iff_vec_mem B hr hrad hd x la' b hla _ w⟩

end Radius

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
