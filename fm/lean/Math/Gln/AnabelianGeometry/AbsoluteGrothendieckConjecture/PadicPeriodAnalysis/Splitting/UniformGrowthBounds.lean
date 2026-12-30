import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.BoundedOperators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.DenseValueGroup

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

theorem growth_op [CompleteSpace C'] [IsAlgClosed C'] (B : polydiscConnectionBundle p C' g act d) {r : ℝ}
    (hr : 0 < r) (hrad : r ∈ admissibleNormRadii C' p) (hd : derivationBoundAtRadius d r) (x : C') {L s : ℝ}
    (hL : 0 ≤ L) (hs : L < s)
    (hall : ∀ w ∈ idempotentBundleSections (B.e r) r, w ∈ sectionsOfGrowthLe B x L r) :
    ∃ K : ℝ, ∀ w ∈ idempotentBundleSections (B.e r) r, ∀ k : ℕ,
      vectorGaussNorm r ((shiftedConnection B x)^[k] w) ≤ K * s ^ k * vectorGaussNorm r w := by
  haveI : CompleteSpace (bundleSectionSpace B hr) := bundleSectionSpace_complete B hr
  set T := shiftedConnectionOperator B hr hrad hd x with hT
  set a : ℝ := (L + s) / 2 with ha
  have haL : L < a := by rw [ha]; linarith
  have has : a < s := by rw [ha]; linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨c, hc1, hc2⟩ := exists_norm_between_of_isAlgClosed (K := C') ha0 has
  have hc0 : 0 < ‖c‖ := ha0.trans hc1
  have hcne : c ≠ 0 := norm_pos_iff.mp hc0
  let gk : ℕ → bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr := fun k => (c⁻¹) ^ k • T ^ k
  have hgk : ∀ k (w : bundleSectionSpace B hr), ‖gk k w‖ = (‖c‖⁻¹) ^ k * ‖(T ^ k) w‖ := by
    intro k w
    simp only [gk, ContinuousLinearMap.smul_apply, norm_smul, norm_pow, norm_inv]
  have hpt : ∀ w : bundleSectionSpace B hr, ∃ C, ∀ k, ‖gk k w‖ ≤ C := by
    intro w
    have hw := (sectionsOfGrowthLe_iff B hr hrad hd x L w).1 (hall w.vec w.vec_mem) a haL
    obtain ⟨K, hK⟩ := hw
    refine ⟨|K|, fun k => ?_⟩
    rw [hgk]
    have h1 : ‖(T ^ k) w‖ ≤ |K| * a ^ k :=
      (hK k).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (pow_nonneg ha0.le k))
    have h2 : a ^ k ≤ ‖c‖ ^ k := pow_le_pow_left₀ ha0.le hc1.le k
    have h3 : 0 < ‖c‖ ^ k := pow_pos hc0 k
    calc (‖c‖⁻¹) ^ k * ‖(T ^ k) w‖ ≤ (‖c‖⁻¹) ^ k * (|K| * ‖c‖ ^ k) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg K)))
            (by positivity)
      _ = |K| := by rw [inv_pow]; field_simp
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C, fun w hw k => ?_⟩
  let W : bundleSectionSpace B hr := normedSections.mk hr w hw
  have hWv : W.vec = w := rfl
  have e1 : vectorGaussNorm r ((shiftedConnection B x)^[k] w) = ‖(T ^ k) W‖ := by
    rw [normedSections.norm_def, hT, shiftedConnectionOperator_pow_vec, hWv]
  have e2 : vectorGaussNorm r w = ‖W‖ := by rw [normedSections.norm_def, hWv]
  rw [e1, e2]
  have h3 : 0 < ‖c‖ ^ k := pow_pos hc0 k
  have hTk : ‖(T ^ k) W‖ = ‖c‖ ^ k * ‖gk k W‖ := by
    rw [hgk, inv_pow, ← mul_assoc, mul_inv_cancel₀ h3.ne', one_mul]
  have hg : ‖gk k W‖ ≤ C * ‖W‖ := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _))
  have h2 : ‖c‖ ^ k ≤ s ^ k := pow_le_pow_left₀ hc0.le hc2.le k
  rw [hTk]
  calc ‖c‖ ^ k * ‖gk k W‖ ≤ ‖c‖ ^ k * (C * ‖W‖) := mul_le_mul_of_nonneg_left hg h3.le
    _ ≤ s ^ k * (C * ‖W‖) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg hC0 (norm_nonneg _))
    _ = C * s ^ k * ‖W‖ := by ring

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
