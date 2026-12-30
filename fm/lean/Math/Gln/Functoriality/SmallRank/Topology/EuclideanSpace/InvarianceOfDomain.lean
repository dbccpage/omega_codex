import Mathlib
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Statement
section
open MeasureTheory Polynomial
noncomputable section
namespace UniformisedCohomology
namespace DeterminantPolynomialIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_det_poly (A : E →L[ℝ] E) : ∃ P : ℝ[X], P.natDegree ≤ Module.finrank ℝ E ∧
    ∀ t : ℝ, P.eval t = (ContinuousLinearMap.id ℝ E + t • A).det := by
  classical
  let b := Module.finBasis ℝ E
  let M := LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
  refine ⟨Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix _ _ ℝ).map C), ?_, fun t => ?_⟩
  · simpa using Polynomial.natDegree_det_X_add_C_le M 1
  · have h1 : (ContinuousLinearMap.id ℝ E + t • A).det
        = Matrix.det (LinearMap.toMatrix b b ((ContinuousLinearMap.id ℝ E + t • A : E →L[ℝ] E) : E →ₗ[ℝ] E)) := by
      rw [LinearMap.det_toMatrix]
    rw [h1]
    have h2 : eval t (Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix _ _ ℝ).map C))
        = (evalRingHom t) (Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix _ _ ℝ).map C)) := rfl
    rw [h2, RingHom.map_det]
    congr 1
    have h3 : ((ContinuousLinearMap.id ℝ E + t • A : E →L[ℝ] E) : E →ₗ[ℝ] E)
        = LinearMap.id + t • (A : E →ₗ[ℝ] E) := by
      ext x; simp
    have h4 : LinearMap.toMatrix b b (LinearMap.id + t • (A : E →ₗ[ℝ] E)) = 1 + t • M := by
      rw [map_add, map_smul, LinearMap.toMatrix_id]
    rw [h3, h4]
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply]
    by_cases hij : i = j
    · simp [hij]; ring
    · simp [hij]; ring

theorem eval_one_eq_sum {n : ℕ} (v : Fin (n + 1) → ℝ) (hv : Function.Injective v) (P : ℝ[X])
    (hP : P.natDegree ≤ n) :
    P.eval 1 = ∑ i, (Lagrange.basis Finset.univ v i).eval 1 * P.eval (v i) := by
  have hd : P.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hP)
  have h := Lagrange.eq_interpolate (s := Finset.univ) (v := v) (f := P) hv.injOn hd
  conv_lhs => rw [h]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

theorem sum_eval_basis {n : ℕ} (v : Fin (n + 1) → ℝ) (hv : Function.Injective v) :
    ∑ i, (Lagrange.basis Finset.univ v i).eval 1 = 1 := by
  have h := Lagrange.sum_basis (s := Finset.univ) (v := v) hv.injOn ⟨0, Finset.mem_univ _⟩
  have := congrArg (Polynomial.eval 1) h
  simpa [Polynomial.eval_finsetSum] using this

theorem integral_det_const {X : Type*} [MeasurableSpace X] (μ : Measure X) (A : X → E →L[ℝ] E) (c ε : ℝ)
    (hε : 0 < ε)
    (hint : ∀ t : ℝ, Integrable (fun x => (ContinuousLinearMap.id ℝ E + t • A x).det) μ)
    (hc : ∀ t : ℝ, 0 < t → t < ε → ∫ x, (ContinuousLinearMap.id ℝ E + t • A x).det ∂μ = c) :
    ∫ x, (ContinuousLinearMap.id ℝ E + A x).det ∂μ = c := by
  set n := Module.finrank ℝ E
  let v : Fin (n + 1) → ℝ := fun i => ε * ((i : ℝ) + 1) / ((n : ℝ) + 2)
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hv : Function.Injective v := fun i j h => by
    simp only [v] at h
    have h2 : ((i : ℕ) : ℝ) = (j : ℕ) := by
      field_simp at h
      nlinarith [h]
    exact Fin.ext (by exact_mod_cast h2)
  have hv0 : ∀ i, 0 < v i := fun i => by simp only [v]; positivity
  have hv1 : ∀ i, v i < ε := fun i => by
    simp only [v]
    rw [div_lt_iff₀ hn]
    have : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    nlinarith
  let w : Fin (n + 1) → ℝ := fun i => (Lagrange.basis Finset.univ v i).eval 1
  have hpt : ∀ x, (ContinuousLinearMap.id ℝ E + A x).det
      = ∑ i, w i * (ContinuousLinearMap.id ℝ E + v i • A x).det := fun x => by
    obtain ⟨P, hP, he⟩ := exists_det_poly (A x)
    have := eval_one_eq_sum v hv P hP
    simp only [he, one_smul] at this
    exact this
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => (hint (v i)).const_mul _]
  simp_rw [integral_const_mul, hc _ (hv0 _) (hv1 _)]
  rw [← Finset.sum_mul, sum_eval_basis v hv, one_mul]

end DeterminantPolynomialIntegral
end UniformisedCohomology
end
end
section
open MeasureTheory Metric Set Topology
noncomputable section
namespace UniformisedCohomology
namespace RetractionEstimates
section N
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem in_out_bound (g : E → E) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖g x - g y‖ ≤ C * ‖x - y‖)
    (h0 : ∀ x, ‖x‖ = 1 → g x = 0) (x y : E) (hx : ‖x‖ ≤ 1) (hy : 1 < ‖y‖) :
    ‖g x‖ ≤ 2 * C * ‖x - y‖ := by
  have hyp : 0 < ‖y‖ := by linarith
  let z : E := ‖y‖⁻¹ • y
  have hz : ‖z‖ = 1 := by
    simp only [z, norm_smul, norm_inv, norm_norm]
    field_simp
  have h1 := hL x z hx hz.le
  rw [h0 z hz, sub_zero] at h1
  have h2 : ‖y - z‖ = ‖y‖ - 1 := by
    have : y - z = (1 - ‖y‖⁻¹) • y := by simp only [z, sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_of_nonneg]
    · field_simp
    · have := inv_le_one_of_one_le₀ hy.le
      linarith
  have h3 : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := norm_sub_le_norm_sub_add_norm_sub x y z
  have h4 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le y x
  have h5 : ‖x - z‖ ≤ 2 * ‖x - y‖ := by linarith
  calc ‖g x‖ ≤ C * ‖x - z‖ := h1
    _ ≤ C * (2 * ‖x - y‖) := by gcongr
    _ = 2 * C * ‖x - y‖ := by ring

theorem ext_zero (g : E → E) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖g x - g y‖ ≤ C * ‖x - y‖)
    (h0 : ∀ x, ‖x‖ = 1 → g x = 0) (x y : E) :
    ‖(if ‖x‖ ≤ 1 then g x else 0) - (if ‖y‖ ≤ 1 then g y else 0)‖ ≤ 2 * C * ‖x - y‖ := by
  have hn : 0 ≤ ‖x - y‖ := norm_nonneg _
  by_cases hx : ‖x‖ ≤ 1 <;> by_cases hy : ‖y‖ ≤ 1
  · simp only [hx, hy, if_true]
    nlinarith [hL x y hx hy]
  · simp only [hx, hy, if_true, if_false, sub_zero]
    exact in_out_bound g C hC hL h0 x y hx (not_le.1 hy)
  · simp only [hx, hy, if_true, if_false, zero_sub, norm_neg]
    rw [norm_sub_rev x y]
    exact in_out_bound g C hC hL h0 y x hy (not_le.1 hx)
  · simp only [hx, hy, if_false, sub_zero, norm_zero]
    positivity

theorem exists_add_eq [CompleteSpace E] (G : E → E) (K : NNReal) (hK : K < 1) (hG : LipschitzWith K G) (y : E) :
    ∃ x, x + G x = y := by
  have hT : ContractingWith K (fun x => y - G x) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    have : dist (y - G a) (y - G b) = dist (G a) (G b) := dist_sub_left _ _ _
    rw [this]
    exact hG.dist_le_mul a b
  refine ⟨hT.fixedPoint _, ?_⟩
  have := hT.fixedPoint_isFixedPt
  have h2 : y - G (hT.fixedPoint _) = hT.fixedPoint _ := this
  nth_rw 1 [← h2]
  abel
end N

section I
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem det_zero [FiniteDimensional ℝ E] (R : E → E) (A : E →L[ℝ] E) (x : E) (hR : HasFDerivAt R A x)
    (h1 : ∀ᶠ y in 𝓝 x, ‖R y‖ = 1) : A.det = 0 := by
  by_contra hdet
  have hu : IsUnit (A : E →ₗ[ℝ] E) := (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  obtain ⟨v, hv⟩ := ((Module.End.isUnit_iff _).1 hu).2 (R x)
  have hq := hR.inner ℝ hR
  have hc : (fun y => (inner ℝ (R y) (R y) : ℝ)) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [h1] with y hy
    rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have h0 := (hq.congr_of_eventuallyEq hc.symm).unique (hasFDerivAt_const (1 : ℝ) x)
  have h2 := congrArg (fun L => L v) h0
  have hv' : A v = R x := hv
  simp [fderivInnerCLM_apply, hv'] at h2
  have h3 : ‖R x‖ = 1 := h1.self_of_nhds
  simp_all
end I

end RetractionEstimates
end UniformisedCohomology
end
end
section
open MeasureTheory Metric Set Topology
noncomputable section
namespace UniformisedCohomology
namespace NoRetraction
open RetractionEstimates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem det_pos_small (K : Set (E →L[ℝ] E)) (hK : IsCompact K) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ∀ A ∈ K, 0 < (ContinuousLinearMap.id ℝ E + t • A).det := by
  let φ : ℝ × (E →L[ℝ] E) → ℝ := fun p => (ContinuousLinearMap.id ℝ E + p.1 • p.2).det
  have hφ : Continuous φ := ContinuousLinearMap.continuous_det.comp (by fun_prop)
  have hW : IsOpen (φ ⁻¹' Ioi 0) := isOpen_Ioi.preimage hφ
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ φ ⁻¹' Ioi 0 := by
    rintro ⟨t, A⟩ ⟨ht, -⟩
    have ht' : t = 0 := ht
    subst ht'
    have h1 : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id
    simp [φ, h1]
  obtain ⟨u, v, hu, -, h0u, hKv, huv⟩ := generalized_tube_lemma isCompact_singleton hK hW hsub
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  refine ⟨ε, hε, fun t ht A hA => ?_⟩
  have : (t, A) ∈ u ×ˢ v := ⟨hb (by simpa [Real.dist_eq] using ht), hKv hA⟩
  exact huv this

variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem integral_small (g : E → E) (D : E → E →L[ℝ] E) (C t : ℝ) (hC : 0 ≤ C) (ht0 : 0 < t) (ht1 : t < 1)
    (htC : t * (2 * C) < 1)
    (hgd : ∀ x, ‖x‖ ≤ 1 → HasFDerivAt g (D x) x)
    (hL : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖g x - g y‖ ≤ C * ‖x - y‖)
    (h0 : ∀ x, ‖x‖ = 1 → g x = 0) (h1 : ∀ x, ‖x‖ < 1 → ‖x + g x‖ = 1)
    (hpos : ∀ x, ‖x‖ ≤ 1 → 0 < (ContinuousLinearMap.id ℝ E + t • D x).det) :
    ∫ x in ball (0 : E) 1, (ContinuousLinearMap.id ℝ E + t • D x).det ∂μ = μ.real (ball (0 : E) 1) := by
  let F : E → E := fun x => x + t • g x
  have hmem : ∀ x, x ∈ ball (0 : E) 1 ↔ ‖x‖ < 1 := fun x => by simp
  have hinj : InjOn F (ball (0 : E) 1) := by
    intro x hx y hy hxy
    have hx' := ((hmem x).1 hx).le
    have hy' := ((hmem y).1 hy).le
    have h2 : x - y = t • (g y - g x) := by
      have : x + t • g x = y + t • g y := hxy
      linear_combination (norm := module) this
    have h3 : ‖x - y‖ ≤ t * (C * ‖x - y‖) := by
      have e : ‖x - y‖ = t * ‖g y - g x‖ := by rw [h2, norm_smul, Real.norm_of_nonneg ht0.le]
      have h6 := hL y x hy' hx'
      rw [norm_sub_rev y x] at h6
      calc ‖x - y‖ = t * ‖g y - g x‖ := e
        _ ≤ t * (C * ‖x - y‖) := by gcongr
    have h4 : 0 ≤ ‖x - y‖ := norm_nonneg _
    have h5 : ‖x - y‖ = 0 := by
      by_contra hne
      have hp : 0 < ‖x - y‖ := lt_of_le_of_ne h4 (Ne.symm hne)
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h5)
  have hto : ∀ x, ‖x‖ < 1 → ‖F x‖ < 1 := fun x hx => by
    have : F x = (1 - t) • x + t • (x + g x) := by
      simp only [F, sub_smul, one_smul, smul_add]; abel
    rw [this]
    calc _ ≤ ‖(1 - t) • x‖ + ‖t • (x + g x)‖ := norm_add_le _ _
      _ = (1 - t) * ‖x‖ + t * 1 := by
        rw [norm_smul, norm_smul, h1 x hx, Real.norm_of_nonneg (sub_nonneg.2 ht1.le),
          Real.norm_of_nonneg ht0.le]
      _ < 1 := by
        have : 0 < 1 - t := sub_pos.2 ht1
        nlinarith
  have hsurj : ∀ y, ‖y‖ < 1 → ∃ x, ‖x‖ < 1 ∧ F x = y := by
    intro y hy
    let G : E → E := fun x => t • (if ‖x‖ ≤ 1 then g x else 0)
    let K : NNReal := ⟨t * (2 * C), by positivity⟩
    have hG : LipschitzWith K G := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      simp only [G, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ht0.le]
      have := ext_zero g C hC hL h0 a b
      calc _ ≤ t * (2 * C * ‖a - b‖) := by gcongr
        _ = _ := by
          have hKc : (K : ℝ) = t * (2 * C) := rfl
          rw [hKc]; ring
    obtain ⟨x, hx⟩ := exists_add_eq G K (by exact_mod_cast htC) hG y
    by_cases hx1 : ‖x‖ < 1
    · refine ⟨x, hx1, ?_⟩
      simpa [G, F, hx1.le] using hx
    · exfalso
      have hG0 : G x = 0 := by
        simp only [G]
        by_cases h : ‖x‖ ≤ 1
        · have : ‖x‖ = 1 := le_antisymm h (not_lt.1 hx1)
          simp [h, h0 x this]
        · simp [h]
      rw [hG0, add_zero] at hx
      exact hx1 (hx ▸ hy)
  have himg : F '' ball (0 : E) 1 = ball (0 : E) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem _).2 (hto x ((hmem x).1 hx))
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hsurj y ((hmem y).1 hy)
      exact ⟨x, (hmem x).2 hx, rfl⟩
  have hF' : ∀ x ∈ ball (0 : E) 1, HasFDerivWithinAt F (ContinuousLinearMap.id ℝ E + t • D x) (ball (0 : E) 1) x := by
    intro x hx
    exact ((hasFDerivAt_id x).add ((hgd x ((hmem x).1 hx).le).const_smul t)).hasFDerivWithinAt
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul μ (measurableSet_ball (x := (0 : E)) (ε := 1)) hF' hinj (fun _ => (1 : ℝ))
  rw [himg] at hcv
  simp only [integral_const, smul_eq_mul, mul_one, MeasurableSet.univ, measureReal_restrict_apply, univ_inter] at hcv
  rw [hcv]
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  exact (abs_of_pos (hpos x ((hmem x).1 hx).le)).symm

include μ in
theorem no_retraction (Ω : Set E) (hΩ : IsOpen Ω) (hB : closedBall (0 : E) 1 ⊆ Ω) (g : E → E)
    (hg : ContDiffOn ℝ 1 g Ω) (h0 : ∀ x, ‖x‖ = 1 → g x = 0) (h1 : ∀ x, ‖x‖ < 1 → ‖x + g x‖ = 1) : False := by
  have hBc : IsCompact (closedBall (0 : E) 1) := isCompact_closedBall 0 1
  have hmemB : ∀ x : E, x ∈ closedBall (0 : E) 1 ↔ ‖x‖ ≤ 1 := fun x => by simp
  let D := fderiv ℝ g
  have hgdΩ : ∀ x ∈ Ω, HasFDerivAt g (D x) x := fun x hx =>
    ((hg.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hgd : ∀ x, ‖x‖ ≤ 1 → HasFDerivAt g (D x) x := fun x hx => hgdΩ x (hB ((hmemB x).2 hx))
  have hDc : ContinuousOn D Ω := hg.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hDB : ContinuousOn D (closedBall (0 : E) 1) := hDc.mono hB
  obtain ⟨C0, hC0⟩ := hBc.exists_bound_of_continuousOn hDB
  let C := max C0 0
  have hC : 0 ≤ C := le_max_right _ _
  have hL : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖g x - g y‖ ≤ C * ‖x - y‖ := fun x y hx hy =>
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f' := D) (s := closedBall (0 : E) 1)
      (fun z hz => (hgd z ((hmemB z).1 hz)).hasFDerivWithinAt)
      (fun z hz => (hC0 z hz).trans (le_max_left _ _)) (convex_closedBall 0 1)
      ((hmemB y).2 hy) ((hmemB x).2 hx)
  obtain ⟨ε₁, hε₁, hpos⟩ := det_pos_small (D '' closedBall (0 : E) 1) (hBc.image_of_continuousOn hDB)
  let ε := min ε₁ (min 1 (1 / (2 * C + 1)))
  have hε : 0 < ε := by simp only [ε, lt_min_iff]; exact ⟨hε₁, one_pos, by positivity⟩
  have hkey : ∀ t : ℝ, 0 < t → t < ε → ∫ x in ball (0 : E) 1, (ContinuousLinearMap.id ℝ E + t • D x).det ∂μ
      = μ.real (ball (0 : E) 1) := by
    intro t ht0 ht
    have ht1 : t < ε₁ := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : t < 1 := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
    have ht3 : t < 1 / (2 * C + 1) := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
    have hc1 : 0 < 2 * C + 1 := by positivity
    have htC : t * (2 * C) < 1 := by
      rw [lt_div_iff₀ hc1] at ht3
      nlinarith
    refine integral_small μ g D C t hC ht0 ht2 htC hgd hL h0 h1 fun x hx => ?_
    exact hpos t (by rwa [abs_of_pos ht0]) _ ⟨x, (hmemB x).2 hx, rfl⟩
  have hint : ∀ t : ℝ, Integrable (fun x => (ContinuousLinearMap.id ℝ E + t • D x).det) (μ.restrict (ball (0 : E) 1)) := by
    intro t
    have hc : ContinuousOn (fun x => (ContinuousLinearMap.id ℝ E + t • D x).det) (closedBall (0 : E) 1) :=
      ContinuousLinearMap.continuous_det.comp_continuousOn (continuousOn_const.add (hDB.const_smul t))
    exact (hc.integrableOn_compact hBc).mono_set ball_subset_closedBall
  have hfin := DeterminantPolynomialIntegral.integral_det_const (μ.restrict (ball (0 : E) 1)) D _ ε hε hint hkey
  have hz : ∫ x in ball (0 : E) 1, (ContinuousLinearMap.id ℝ E + D x).det ∂μ = 0 := by
    rw [← integral_zero E ℝ (μ := μ.restrict (ball (0 : E) 1))] 
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    have hx' : ‖x‖ < 1 := by simpa using hx
    refine det_zero (fun y => y + g y) _ x ((hasFDerivAt_id x).add (hgd x hx'.le)) ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact h1 y (by simpa using hy)
  rw [hz] at hfin
  have hp : 0 < μ (ball (0 : E) 1) := measure_ball_pos μ 0 one_pos
  have hfinite : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have := (measureReal_def μ (ball (0 : E) 1)) ▸ hfin
  exact absurd this.symm (ENNReal.toReal_pos hp.ne' hfinite).ne'

end NoRetraction
end UniformisedCohomology
end
end
section
open MeasureTheory Metric Set Topology
noncomputable section
namespace UniformisedCohomology
namespace BrouwerFixedPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (μ : Measure E) [μ.IsAddHaarMeasure]

include μ in
theorem smooth_fixed (p : E → E) (hp : ContDiff ℝ 1 p) (hlt : ∀ x, ‖x‖ ≤ 1 → ‖p x‖ < 1)
    (hfix : ∀ x, ‖x‖ ≤ 1 → p x ≠ x) : False := by
  let u : E → E := fun x => x - p x
  let a : E → ℝ := fun x => inner ℝ x (u x)
  let b : E → ℝ := fun x => ‖u x‖ ^ 2
  let c : E → ℝ := fun x => 1 - ‖x‖ ^ 2
  let d : E → ℝ := fun x => a x ^ 2 + b x * c x
  let l : E → ℝ := fun x => (-a x + √(d x)) / b x
  let g : E → E := fun x => l x • u x
  let Ω : Set E := {x | 0 < b x} ∩ {x | 0 < d x}
  have hu : ContDiff ℝ 1 u := contDiff_id.sub hp
  have ha : ContDiff ℝ 1 a := contDiff_id.inner ℝ hu
  have hb : ContDiff ℝ 1 b := hu.norm_sq ℝ
  have hc : ContDiff ℝ 1 c := contDiff_const.sub (contDiff_id.norm_sq ℝ)
  have hd : ContDiff ℝ 1 d := (ha.pow 2).add (hb.mul hc)
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const hb.continuous).inter (isOpen_lt continuous_const hd.continuous)
  have hg : ContDiffOn ℝ 1 g Ω := by
    have h1 : ContDiffOn ℝ 1 (fun x => √(d x)) Ω := hd.contDiffOn.sqrt fun x hx => hx.2.ne'
    have h2 : ContDiffOn ℝ 1 l Ω := (ha.neg.contDiffOn.add h1).div hb.contDiffOn fun x hx => hx.1.ne'
    exact h2.smul hu.contDiffOn
  have hapos : ∀ x, ‖x‖ = 1 → 0 < a x := fun x hx => by
    have h1 : a x = ‖x‖ ^ 2 - inner ℝ x (p x) := by
      simp only [a, u, inner_sub_right, real_inner_self_eq_norm_sq]
    have h2 : (inner ℝ x (p x) : ℝ) ≤ ‖x‖ * ‖p x‖ := real_inner_le_norm _ _
    have h3 := hlt x hx.le
    rw [hx, one_mul] at h2
    rw [h1, hx]
    linarith
  have hbpos : ∀ x, ‖x‖ ≤ 1 → 0 < b x := fun x hx => by
    have : u x ≠ 0 := fun h => hfix x hx (sub_eq_zero.1 h).symm
    simp only [b]
    positivity
  have hB : closedBall (0 : E) 1 ⊆ Ω := fun x hx => by
    have hx' : ‖x‖ ≤ 1 := by simpa using hx
    refine ⟨hbpos x hx', ?_⟩
    rcases hx'.eq_or_lt with h | h
    · have := hapos x h
      simp only [mem_ofPred_eq, d, c, h]
      nlinarith
    · have h1 : 0 < c x := by simp only [c]; nlinarith [norm_nonneg x]
      have h2 := mul_pos (hbpos x hx') h1
      simp only [mem_ofPred_eq, d]
      nlinarith [sq_nonneg (a x)]
  have h0 : ∀ x, ‖x‖ = 1 → g x = 0 := fun x hx => by
    have h1 : d x = a x ^ 2 := by simp [d, c, hx]
    have h2 : l x = 0 := by
      simp only [l, h1, Real.sqrt_sq (hapos x hx).le]
      simp
    simp [g, h2]
  have h1 : ∀ x, ‖x‖ < 1 → ‖x + g x‖ = 1 := fun x hx => by
    have hbx := hbpos x hx.le
    have hdx : 0 < d x := (hB (by simpa using hx.le)).2
    have hs : √(d x) ^ 2 = d x := Real.sq_sqrt hdx.le
    have hl : l x * b x = -a x + √(d x) := by simp only [l]; field_simp
    have hsq : ‖x + g x‖ ^ 2 = 1 := by
      have hin : (inner ℝ x (g x) : ℝ) = l x * a x := by simp only [g, a, inner_smul_right]
      have hng : ‖g x‖ ^ 2 = l x ^ 2 * b x := by
        simp only [g, b, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [norm_add_sq_real, hin, hng]
      have hc' : ‖x‖ ^ 2 = 1 - c x := by simp only [c]; ring
      have hq : b x * (2 * (l x * a x) + l x ^ 2 * b x - c x) = 0 := by
        have : b x * (2 * (l x * a x) + l x ^ 2 * b x - c x)
            = 2 * a x * (l x * b x) + (l x * b x) ^ 2 - b x * c x := by ring
        rw [this, hl]
        simp only [d] at hs
        nlinarith
      have hq' := (mul_eq_zero.1 hq).resolve_left hbx.ne'
      rw [hc']
      linarith
    have hnn : 0 ≤ ‖x + g x‖ := norm_nonneg _
    nlinarith
  exact NoRetraction.no_retraction μ Ω hΩ hB g hg h0 h1

include μ in
theorem brouwer_ball (H : E → E) (hc : Continuous H) (hm : ∀ x, ‖x‖ ≤ 1 → ‖H x‖ ≤ 1) :
    ∃ x, ‖x‖ ≤ 1 ∧ H x = x := by
  by_contra hno
  push Not at hno
  have hBc : IsCompact (closedBall (0 : E) 1) := isCompact_closedBall 0 1
  obtain ⟨x₀, hx₀, hmin⟩ := hBc.exists_isMinOn ⟨0, by simp⟩
    (f := fun x => ‖x - H x‖) (by fun_prop)
  have hx₀' : ‖x₀‖ ≤ 1 := by simpa using hx₀
  set δ := ‖x₀ - H x₀‖ with hδdef
  have hδ : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 (hno x₀ hx₀').symm)
  obtain ⟨q, hq, hqd, -⟩ := hc.exists_contDiff_approx (ε := fun _ => δ / 4) 1 continuous_const
    (fun _ => by positivity)
  have hs : 0 < 1 + δ / 2 := by positivity
  let p : E → E := fun x => (1 + δ / 2)⁻¹ • q x
  have hqp : ∀ x, q x = (1 + δ / 2) • p x := fun x => by
    simp only [p, smul_smul]
    rw [mul_inv_cancel₀ hs.ne', one_smul]
  have hlt : ∀ x, ‖x‖ ≤ 1 → ‖p x‖ < 1 := fun x hx => by
    have h1 : ‖q x‖ ≤ ‖H x‖ + δ / 4 := by
      have := hqd x
      rw [dist_eq_norm] at this
      have h2 := norm_sub_norm_le (q x) (H x)
      linarith
    have h2 := hm x hx
    simp only [p, norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
    rw [inv_mul_lt_iff₀ hs]
    linarith
  refine smooth_fixed μ p (contDiff_const.smul hq) hlt fun x hx hpx => ?_
  have h1 : δ ≤ ‖x - H x‖ := hmin (by simpa using hx)
  have h2 : x - H x = (q x - H x) - (δ / 2) • x := by
    rw [hqp x, hpx, add_smul, one_smul]
    abel
  have h3 : ‖x - H x‖ ≤ ‖q x - H x‖ + ‖(δ / 2) • x‖ := by
    rw [h2]; exact norm_sub_le _ _
  have h4 : ‖q x - H x‖ < δ / 4 := by simpa [dist_eq_norm] using hqd x
  have h5 : ‖(δ / 2) • x‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg x]
  have h6 : ‖x‖ < 1 := by
    have := hlt x hx
    rwa [hpx] at this
  have h7 : ‖(δ / 2) • x‖ ≤ δ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg x]
  linarith

end BrouwerFixedPoint

namespace BrouwerFixedPoint
def clamp {n : ℕ} (y : Fin n → ℝ) : Fin n → ℝ := fun i => max (-1) (min 1 (y i))

theorem clamp_cont {n : ℕ} : Continuous (clamp (n := n)) := by
  unfold clamp
  fun_prop

theorem clamp_norm {n : ℕ} (y : Fin n → ℝ) : ‖clamp y‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  simp only [clamp]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp_eq {n : ℕ} (y : Fin n → ℝ) (hy : ‖y‖ ≤ 1) : clamp y = y := by
  funext i
  have h := (norm_le_pi_norm y i).trans hy
  rw [Real.norm_eq_abs, abs_le] at h
  simp only [clamp]
  rw [min_eq_right h.2, max_eq_right h.1]

theorem brouwer_cube {n : ℕ} (h : (Fin n → ℝ) → Fin n → ℝ) (hc : ContinuousOn h (closedBall 0 1))
    (hm : ∀ x, ‖x‖ ≤ 1 → ‖h x‖ ≤ 1) : ∃ x, ‖x‖ ≤ 1 ∧ h x = x := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let T : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) := (e.symm : _)
  let R : ℝ := max 1 ‖T‖
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  let H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => R⁻¹ • T (h (clamp (R • e x)))
  have hcl : Continuous fun x : EuclideanSpace ℝ (Fin n) => clamp (R • e x) :=
    clamp_cont.comp (e.continuous.const_smul R)
  have hhc : Continuous fun x : EuclideanSpace ℝ (Fin n) => h (clamp (R • e x)) :=
    hc.comp_continuous hcl fun x => by simpa using clamp_norm _
  have hH : Continuous H := (T.continuous.comp hhc).const_smul R⁻¹
  have hHm : ∀ x, ‖H x‖ ≤ 1 := fun x => by
    have h1 : ‖h (clamp (R • e x))‖ ≤ 1 := hm _ (clamp_norm _)
    have h2 : ‖T (h (clamp (R • e x)))‖ ≤ ‖T‖ * 1 :=
      (T.le_opNorm _).trans (by gcongr)
    have h3 : ‖T‖ ≤ R := le_max_right _ _
    simp only [H, norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
    rw [inv_mul_le_iff₀ hR]
    linarith
  obtain ⟨x, -, hx⟩ := brouwer_ball volume H hH fun x _ => hHm x
  let y := R • e x
  have hy : h (clamp y) = y := by
    have h1 : e (H x) = R⁻¹ • h (clamp y) := by
      simp only [H, map_smul, T]
      simp [y]
    rw [hx] at h1
    have h2 : R • e x = h (clamp y) := by
      rw [h1, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    exact h2.symm
  have hy1 : ‖y‖ ≤ 1 := by
    rw [← hy]; exact hm _ (clamp_norm _)
  refine ⟨y, hy1, ?_⟩
  rw [← clamp_eq y hy1] 
  nth_rw 2 [clamp_eq y hy1]
  exact hy
end BrouwerFixedPoint
end UniformisedCohomology
end
end
section
open Metric Set Topology
noncomputable section
namespace UniformisedCohomology
namespace InvarianceOfDomainLemmas
variable {n : ℕ}

theorem dense_compl_sphere (hn : 0 < n) (P : (Fin n → ℝ) → Fin n → ℝ) (hP : ContDiff ℝ 1 P)
    (c : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε) : Dense (P '' sphere c ε)ᶜ := by
  classical
  let Q : (i : Fin n) → ℝ → ({j // j ≠ i} → ℝ) → Fin n → ℝ := fun i r z =>
    P fun j => if h : j ≠ i then z ⟨j, h⟩ else r
  have hQ : ∀ i r, ContDiff ℝ 1 (Q i r) := fun i r => by
    refine hP.comp (contDiff_pi.2 fun j => ?_)
    by_cases h : j ≠ i
    · simp only [h, ne_eq, not_false_eq_true, dite_true]
      exact contDiff_apply ℝ ℝ (⟨j, h⟩ : {j // j ≠ i})
    · simp only [h, dite_false]
      exact contDiff_const
  have hsub : P '' sphere c ε ⊆ ⋃ p : Fin n × Bool, range (Q p.1 (c p.1 + if p.2 then ε else -ε)) := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : ‖y - c‖ = ε := by simpa [dist_eq_norm] using hy
    have : ∃ i, ε ≤ |y i - c i| := by
      by_contra hno
      push Not at hno
      have : ‖y - c‖ < ε := (pi_norm_lt_iff hε).2 fun i => by simpa using hno i
      exact this.ne hy'
    obtain ⟨i, hi⟩ := this
    have hle : |y i - c i| ≤ ε := by
      have := norm_le_pi_norm (y - c) i
      rw [hy'] at this
      simpa using this
    have heq : |y i - c i| = ε := le_antisymm hle hi
    have hb : ∃ b : Bool, y i = c i + if b then ε else -ε := by
      rcases abs_eq hε.le |>.1 heq with h | h
      · exact ⟨true, by simp; linarith⟩
      · exact ⟨false, by simp; linarith⟩
    obtain ⟨b, hb⟩ := hb
    refine mem_iUnion.2 ⟨(i, b), fun j => y j.1, ?_⟩
    simp only [Q]
    congr 1
    funext j
    by_cases h : j = i
    · subst h
      simp [hb]
    · simp [h]
  have hdim : dimH (P '' sphere c ε) < Module.finrank ℝ (Fin n → ℝ) := by
    refine lt_of_le_of_lt (dimH_mono hsub) ?_
    rw [dimH_iUnion]
    have hb : ∀ p : Fin n × Bool, dimH (range (Q p.1 (c p.1 + if p.2 then ε else -ε))) ≤ ((n - 1 : ℕ) : ENNReal) := by
      intro p
      refine ((hQ _ _).dimH_range_le).trans ?_
      simp [Fintype.card_subtype_compl]
    refine lt_of_le_of_lt (iSup_le hb) ?_
    simp only [Module.finrank_fin_fun]
    exact_mod_cast Nat.sub_lt hn one_pos
  exact dense_compl_of_dimH_lt_finrank hdim

theorem exists_left_inverse (f : (Fin n → ℝ) → Fin n → ℝ) (hc : ContinuousOn f (closedBall 0 1))
    (hi : InjOn f (closedBall 0 1)) :
    ∃ G : (Fin n → ℝ) → Fin n → ℝ, Continuous G ∧ ∀ x, ‖x‖ ≤ 1 → G (f x) = x := by
  have : CompactSpace (closedBall (0 : Fin n → ℝ) 1) := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let e : closedBall (0 : Fin n → ℝ) 1 → Fin n → ℝ := fun x => f x
  have hec : Continuous e := continuousOn_iff_continuous_domRestrict.1 hc
  have hei : Function.Injective e := fun a b h => Subtype.ext (hi a.2 b.2 h)
  have hcl : IsClosedEmbedding e := hec.isClosedEmbedding hei
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension hcl (⟨Subtype.val, continuous_subtype_val⟩ : C(_, Fin n → ℝ))
  refine ⟨G, G.continuous, fun x hx => ?_⟩
  have hx' : x ∈ closedBall (0 : Fin n → ℝ) 1 := by simpa using hx
  exact congrArg (fun L : C(_, Fin n → ℝ) => L ⟨x, hx'⟩) hG

def push (c : Fin n → ℝ) (ε : ℝ) (y : Fin n → ℝ) : Fin n → ℝ := c + max 1 (ε / ‖y - c‖) • (y - c)

theorem push_of_le (c y : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε) (h : ε ≤ ‖y - c‖) : push c ε y = y := by
  have hp : 0 < ‖y - c‖ := lt_of_lt_of_le hε h
  have : ε / ‖y - c‖ ≤ 1 := (div_le_one hp).2 h
  simp [push, max_eq_left this]

theorem push_of_lt (c y : Fin n → ℝ) (ε : ℝ) (hy : y ≠ c) (h : ‖y - c‖ < ε) : push c ε y ∈ sphere c ε := by
  have hp : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have hε : 0 < ε := hp.trans h
  have : 1 ≤ ε / ‖y - c‖ := (one_le_div hp).2 h.le
  simp only [mem_sphere, push, max_eq_right this, dist_eq_norm, add_sub_cancel_left, norm_smul]
  rw [Real.norm_of_nonneg (by positivity)]
  field_simp

theorem push_cont (c : Fin n → ℝ) (ε : ℝ) : ContinuousOn (push c ε) {c}ᶜ := by
  have h1 : ContinuousOn (fun y => ε / ‖y - c‖) {c}ᶜ := by
    refine continuousOn_const.div (by fun_prop) fun y hy => ?_
    exact norm_ne_zero_iff.2 (sub_ne_zero.2 hy)
  have h2 : ContinuousOn (fun y => max 1 (ε / ‖y - c‖)) {c}ᶜ := continuousOn_const.sup h1
  exact continuousOn_const.add (h2.smul (by fun_prop))

theorem center_interior (hn : 0 < n) (f : (Fin n → ℝ) → Fin n → ℝ) (hc : ContinuousOn f (closedBall 0 1))
    (hi : InjOn f (closedBall 0 1)) : f 0 ∈ interior (f '' closedBall 0 1) := by
  by_contra hint
  have hKc : IsCompact (f '' closedBall 0 1) := (isCompact_closedBall 0 1).image_of_continuousOn hc
  obtain ⟨G, hG, hGf⟩ := exists_left_inverse f hc hi
  have hG0 : G (f 0) = 0 := hGf 0 (by simp)
  obtain ⟨ρ, hρ, hρG⟩ := Metric.continuous_iff.1 hG (f 0) (1 / 8) (by norm_num)
  let ε := ρ / 3
  have hε : 0 < ε := by positivity
  have hnear : ∃ c ∈ ball (f 0) ε, c ∉ f '' closedBall 0 1 := by
    by_contra hno
    push Not at hno
    exact hint (mem_interior.2 ⟨ball (f 0) ε, hno, isOpen_ball, mem_ball_self hε⟩)
  obtain ⟨c, hcb, hcK⟩ := hnear
  have hcf : ‖c - f 0‖ < ε := by simpa [dist_eq_norm] using hcb
  have hsmall : ∀ w, ‖w - c‖ ≤ ε → ‖G w‖ < 1 / 8 := fun w hw => by
    have h1 : dist w (f 0) < ρ := by
      rw [dist_eq_norm]
      have : ‖w - f 0‖ ≤ ‖w - c‖ + ‖c - f 0‖ := norm_sub_le_norm_sub_add_norm_sub w c (f 0)
      simp only [ε] at hw hcf
      linarith
    have := hρG w h1
    rwa [hG0, dist_zero_right] at this
  have hS : IsCompact (f '' closedBall 0 1 \ ball c ε) := hKc.diff isOpen_ball
  have hS0 : (0 : Fin n → ℝ) ∉ G '' (f '' closedBall 0 1 \ ball c ε) := by
    rintro ⟨_, ⟨⟨x, hx, rfl⟩, hout⟩, hz⟩
    have hx' : ‖x‖ ≤ 1 := by simpa using hx
    rw [hGf x hx'] at hz
    subst hz
    exact hout (by simpa [dist_comm] using hcb)
  obtain ⟨δ, hδ, hδb⟩ := Metric.isOpen_iff.1 (hS.image hG).isClosed.isOpen_compl 0 hS0
  have hGS : ∀ y ∈ f '' closedBall 0 1 \ ball c ε, δ ≤ ‖G y‖ := fun y hy => by
    by_contra h
    push Not at h
    exact hδb (by simpa using h) ⟨y, hy, rfl⟩
  let η := min (δ / 2) (1 / 8)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ δ / 2 := min_le_left _ _
  have hη2 : η ≤ 1 / 8 := min_le_right _ _
  obtain ⟨P₀, hP₀, hP₀d, -⟩ := hG.exists_contDiff_approx (ε := fun _ => η) 1 continuous_const (fun _ => hη)
  obtain ⟨v, hvb, hvn⟩ := Metric.dense_iff.1 (dense_compl_sphere hn P₀ hP₀ c ε hε) 0 η hη
  have hv : ‖v‖ < η := by simpa using hvb
  let P : (Fin n → ℝ) → Fin n → ℝ := fun x => P₀ x - v
  have hPc : Continuous P := hP₀.continuous.sub continuous_const
  have hPG : ∀ w, ‖P w - G w‖ < 2 * η := fun w => by
    have h1 : ‖P₀ w - G w‖ < η := by simpa [dist_eq_norm] using hP₀d w
    have h2 : P w - G w = (P₀ w - G w) - v := by simp only [P]; abel
    rw [h2]
    have := norm_sub_le (P₀ w - G w) v
    linarith
  have hne : ∀ x, ‖x‖ ≤ 1 → f x ≠ c := fun x hx h => hcK ⟨x, by simpa using hx, h⟩
  let h : (Fin n → ℝ) → Fin n → ℝ := fun x => x - P (push c ε (f x))
  have hcont : ContinuousOn h (closedBall 0 1) := by
    refine continuousOn_id.sub (hPc.comp_continuousOn ((push_cont c ε).comp hc fun x hx => ?_))
    exact hne x (by simpa using hx)
  have hbd : ∀ x, ‖x‖ ≤ 1 → ‖h x‖ ≤ 1 := fun x hx => by
    have hxG : h x = G (f x) - P (push c ε (f x)) := by simp only [h, hGf x hx]
    rw [hxG]
    rcases lt_or_ge ‖f x - c‖ ε with hlt | hge
    · have hw := push_of_lt c (f x) ε (hne x hx) hlt
      have hw' : ‖push c ε (f x) - c‖ = ε := by simpa [dist_eq_norm] using hw
      have h1 := hsmall _ hlt.le
      have h2 := hsmall _ hw'.le
      have h3 := hPG (push c ε (f x))
      have h4 : G (f x) - P (push c ε (f x))
          = G (f x) - (P (push c ε (f x)) - G (push c ε (f x))) - G (push c ε (f x)) := by abel
      rw [h4]
      have h5 := norm_sub_le (G (f x) - (P (push c ε (f x)) - G (push c ε (f x)))) (G (push c ε (f x)))
      have h6 := norm_sub_le (G (f x)) (P (push c ε (f x)) - G (push c ε (f x)))
      linarith
    · rw [push_of_le c _ ε hε hge, norm_sub_rev]
      have := hPG (f x)
      linarith
  obtain ⟨x, hx, hfx⟩ := BrouwerFixedPoint.brouwer_cube h hcont hbd
  have hzero : P (push c ε (f x)) = 0 := by
    have : x - P (push c ε (f x)) = x := hfx
    simpa using this
  rcases lt_or_ge ‖f x - c‖ ε with hlt | hge
  · have hw := push_of_lt c (f x) ε (hne x hx) hlt
    exact hvn ⟨_, hw, (sub_eq_zero.1 hzero)⟩
  · rw [push_of_le c _ ε hε hge] at hzero
    have hmem : f x ∈ f '' closedBall 0 1 \ ball c ε :=
      ⟨⟨x, by simpa using hx, rfl⟩, by simpa [dist_eq_norm] using hge⟩
    have h1 := hGS _ hmem
    have h2 := hPG (f x)
    rw [hzero, zero_sub, norm_neg] at h2
    linarith

end InvarianceOfDomainLemmas

theorem InvarianceOfDomainLemmas.invDomAux (n : ℕ) (U : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → Fin n → ℝ) (hU : IsOpen U)
    (hg : ContinuousOn g U) (hi : InjOn g U) : IsOpen (g '' U) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isOpen_discrete _
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  let a : (Fin n → ℝ) → Fin n → ℝ := fun z => x + r • z
  have ha : MapsTo a (closedBall 0 1) U := fun z hz => by
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    refine hb ?_
    simp only [a, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  have hac : Continuous a := by fun_prop
  have hc : ContinuousOn (g ∘ a) (closedBall 0 1) := hg.comp hac.continuousOn ha
  have hinj : InjOn (g ∘ a) (closedBall 0 1) := fun z hz w hw h => by
    have h1 := hi (ha hz) (ha hw) h
    have h2 : r • z = r • w := add_left_cancel h1
    exact smul_right_injective _ hr.ne' h2
  have h0 := InvarianceOfDomainLemmas.center_interior hn (g ∘ a) hc hinj
  have h1 : (g ∘ a) 0 = g x := by simp [a]
  rw [h1] at h0
  refine Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 h0) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨a z, ha hz, rfl⟩

end UniformisedCohomology
end
end
section
namespace UniformisedCohomology
theorem invDom : InvDom := fun n U g hU hg hi => InvarianceOfDomainLemmas.invDomAux n U g hU hg hi
end UniformisedCohomology
end
section
open Topology
noncomputable section
namespace MiddleDegreeVanishing
namespace InvarianceOfDomainLocalHomeo
theorem open_image {E M : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [T2Space M] [FiniteDimensional ℝ M]
    (h : Module.finrank ℝ E = Module.finrank ℝ M) {U : Set E} (hU : IsOpen U) {g : E → M}
    (hg : ContinuousOn g U) (hi : Set.InjOn g U) : IsOpen (g '' U) := by
  let a : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] E :=
    (LinearEquiv.ofFinrankEq _ _ (by simp)).toContinuousLinearEquiv
  let b : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] M :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [h])).toContinuousLinearEquiv
  have h1 := UniformisedCohomology.invDom _ (a ⁻¹' U) (fun t => b.symm (g (a t))) (hU.preimage a.continuous)
    (b.symm.continuous.comp_continuousOn (hg.comp a.continuous.continuousOn fun _ h => h))
    (fun p hp q hq e => a.injective (hi hp hq (b.symm.injective e)))
  have e : g '' U = b.symm ⁻¹' ((fun t => b.symm (g (a t))) '' (a ⁻¹' U)) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨a.symm t, by simpa using ht, by simp⟩
    · rintro ⟨t, ht, e⟩
      exact ⟨a t, ht, b.symm.injective e⟩
  rw [e]
  exact h1.preimage b.symm.continuous
theorem loc_homeo {E D Y : Type} [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace Y]
    {B : Set E} {N : Set Y} (hB : IsOpen B) (hN : IsOpen N) {s : E → D} {P : E → Y} {u : D → Y} {ρ : Y → E}
    (hs : ContinuousOn s B) (ho : ∀ B' ⊆ B, IsOpen B' → IsOpen (s '' B'))
    (hu : ∀ z ∈ B, u (s z) = P z) (hP : ContinuousOn P B) (hρ : ContinuousOn ρ N) (hm : ∀ z ∈ B, P z ∈ N)
    (hsur : ∀ y ∈ N, ∃ z ∈ B, P z = y) (hl : ∀ z ∈ B, ρ (P z) = z) :
    ∃ e : OpenPartialHomeomorph D Y, e.source = s '' B ∧ Set.EqOn u e e.source := by
  have hρB : Set.MapsTo ρ N B := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hsur y hy
    rwa [hl z hz]
  refine ⟨{ toFun := u, invFun := fun y => s (ρ y), source := s '' B, target := N,
            map_source' := ?_, map_target' := fun y hy => ⟨_, hρB hy, rfl⟩, left_inv' := ?_, right_inv' := ?_,
            open_source := ho B subset_rfl hB, open_target := hN, continuousOn_toFun := ?_,
            continuousOn_invFun := hs.comp hρ hρB }, rfl, fun _ _ => rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hu z hz]
    exact hm z hz
  · rintro _ ⟨z, hz, rfl⟩
    rw [hu z hz, hl z hz]
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hsur y hy
    rw [hl z hz, hu z hz]
  · rw [continuousOn_open_iff (ho B subset_rfl hB)]
    intro V hV
    have e : s '' B ∩ u ⁻¹' V = s '' (B ∩ P ⁻¹' V) := by
      ext y
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, h⟩
        refine ⟨z, ⟨hz, ?_⟩, rfl⟩
        have : u (s z) ∈ V := h
        rwa [hu z hz] at this
      · rintro ⟨z, ⟨hz, h⟩, rfl⟩
        refine ⟨⟨z, hz, rfl⟩, ?_⟩
        show u (s z) ∈ V
        rw [hu z hz]
        exact h
    rw [e]
    exact ho _ Set.inter_subset_left (hP.isOpen_inter_preimage hB hV)
end InvarianceOfDomainLocalHomeo
end MiddleDegreeVanishing
end
end
