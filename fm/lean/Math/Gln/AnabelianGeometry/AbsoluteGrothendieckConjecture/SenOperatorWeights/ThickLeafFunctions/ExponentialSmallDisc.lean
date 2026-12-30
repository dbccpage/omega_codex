import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.PartialDerivative
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.CosetRepresentatives

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}


theorem deg_lim {σ : Type} [Finite σ] {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q < 1) :
    Tendsto (fun d : σ →₀ ℕ => Q ^ d.degree) cofinite (𝓝 0) := by
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp ?_
  refine tendsto_atTop.mpr fun n => eventually_cofinite.mpr ((Finsupp.finite_of_degree_le n).subset ?_)
  intro d hd
  simp only [Set.mem_setOf_eq, not_le] at hd ⊢
  exact hd.le

theorem restr_of_geo (hr : ∀ i, 0 ≤ r i) {g : PS m CC} {Q K : ℝ} (h0 : 0 ≤ Q) (h1 : Q < 1)
    (hg : ∀ I : Fin (m + 1) →₀ ℕ, ‖MvPowerSeries.coeff I g‖ * ∏ i, r i ^ I i ≤ K * Q ^ I.degree) :
    MvPowerSeries.IsRestricted r g := by
  unfold MvPowerSeries.IsRestricted
  simp only [finsupp_prod_pow_eq_prod]
  have := (deg_lim (σ := Fin (m + 1)) h0 h1).const_mul K
  rw [mul_zero] at this
  exact squeeze_zero (fun I => mul_nonneg (norm_nonneg _) (prod_pow_multiIndex_nonneg hr I)) hg this

theorem coeff_ex_le (hL : extendsPadicNorm CC p) (hr : ∀ i, 0 ≤ r i) {y : Fin (m + 1) → CC} {Q : ℝ}
    (hy : ∀ i, r i * ‖y i‖ ≤ Q * expConvergenceRadius p) (I : Fin (m + 1) →₀ ℕ) :
    ‖MvPowerSeries.coeff I (ex y : PS m CC)‖ * ∏ i, r i ^ I i ≤ Q ^ I.degree := by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  rw [GaussPointLeaf.coeff_expSeries, norm_prod, ← Finset.prod_mul_distrib, Finsupp.degree_eq_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg (hr i) _)) fun i _ => ?_
  have h1 : ‖y i ^ I i / ((I i).factorial : CC)‖ ≤ (‖y i‖ / expConvergenceRadius p) ^ I i := norm_pow_div_factorial_le_div_radius_pow₂ hL (y i) (I i)
  refine (mul_le_mul_of_nonneg_right h1 (pow_nonneg (hr i) _)).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (by positivity) (hr i)) ?_ _
  rw [div_mul_eq_mul_div, div_le_iff₀ hom, mul_comm]
  exact hy i

theorem exists_lt_one_le_mul_expConvergenceRadius (hr : ∀ i, 0 ≤ r i) {y : Fin (m + 1) → CC} (hy : ∀ i, r i * ‖y i‖ < expConvergenceRadius p) :
    ∃ Q : ℝ, 0 ≤ Q ∧ Q < 1 ∧ ∀ i, r i * ‖y i‖ ≤ Q * expConvergenceRadius p := by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => r i * ‖y i‖) ⟨0, Finset.mem_univ _⟩
  refine ⟨r j * ‖y j‖ / expConvergenceRadius p, div_nonneg (mul_nonneg (hr j) (norm_nonneg _)) hom.le,
    (div_lt_one hom).mpr (hy j), fun i => ?_⟩
  rw [div_mul_cancel₀ _ hom.ne']
  exact hj i (Finset.mem_univ i)

theorem gaussLe_expSeries_one (hL : extendsPadicNorm CC p) (hr : ∀ i, 0 ≤ r i) {y : Fin (m + 1) → CC}
    (hy : ∀ i, r i * ‖y i‖ < expConvergenceRadius p) : HasGaussNormLe r (ex y : PS m CC) 1 := by
  obtain ⟨Q, h0, h1, hQ⟩ := exists_lt_one_le_mul_expConvergenceRadius hr hy
  exact ⟨restr_of_geo (K := 1) hr h0 h1 fun I => by rw [one_mul]; exact coeff_ex_le hL hr hQ I,
    fun I => (coeff_ex_le hL hr hQ I).trans (pow_le_one₀ h0 h1.le)⟩

theorem Le_ex_sub_one (hL : extendsPadicNorm CC p) (hr : ∀ i, 0 ≤ r i) {y : Fin (m + 1) → CC} {Q : ℝ}
    (h0 : 0 ≤ Q) (h1 : Q < 1) (hy : ∀ i, r i * ‖y i‖ ≤ Q * expConvergenceRadius p) : HasGaussNormLe r (ex y - 1 : PS m CC) Q := by
  classical
  have key : ∀ I : Fin (m + 1) →₀ ℕ, ‖MvPowerSeries.coeff I (ex y - 1 : PS m CC)‖ * ∏ i, r i ^ I i ≤
      Q ^ I.degree ∧ ‖MvPowerSeries.coeff I (ex y - 1 : PS m CC)‖ * ∏ i, r i ^ I i ≤ Q := fun I => by
    rw [map_sub, MvPowerSeries.coeff_one]
    split_ifs with hI
    · subst hI; simp [GaussPointLeaf.coeff_expSeries, h0]
    · rw [sub_zero]
      refine ⟨coeff_ex_le hL hr hy I, (coeff_ex_le hL hr hy I).trans ?_⟩
      exact pow_le_of_le_one h0 h1.le fun hd => hI ((Finsupp.degree_eq_zero_iff I).mp hd)
  exact ⟨restr_of_geo (K := 1) hr h0 h1 fun I => by rw [one_mul]; exact (key I).1, fun I => (key I).2⟩

theorem Le_of_restr {g : PS m CC} (hg : MvPowerSeries.IsRestricted r g) : ∃ K, 0 ≤ K ∧ HasGaussNormLe r g K := by
  have h1 := hg
  unfold MvPowerSeries.IsRestricted at h1
  simp only [finsupp_prod_pow_eq_prod] at h1
  obtain ⟨K, hK⟩ := h1.bddAbove_range_of_cofinite
  exact ⟨max K 0, le_max_right _ _, hg, fun I => (hK ⟨I, rfl⟩).trans (le_max_left _ _)⟩

theorem HLe_pderiv [IsUltrametricDist CC] [CharZero CC] (hr : ∀ i, 0 ≤ r i) (j : Fin (m + 1))
    (hrj : 0 < r j) {B : ℝ} (hB : ∀ a, ‖β j a‖ ≤ B) {f : PS m CC} {K : ℝ} (hf : HLe β r f K) :
    HLe β r (MvPowerSeries.pderiv (R := CC) j f) (max B (r j)⁻¹ * K) := by
  obtain ⟨T, g, rfl, hg⟩ := hf
  refine ⟨T, fun a => MvPowerSeries.C (β j (a j)) * g a + MvPowerSeries.pderiv (R := CC) j (g a), ?_, fun a ha => ?_⟩
  · rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, pderiv_expSeries, smul_eq_mul, smul_eq_mul]; ring
  · have hK := Le_nonneg hr (hg a ha)
    have e1 := gaussLe_mono (gaussLe_mul hr (gaussLe_C (β j (a j))) (hg a ha)) (mul_le_mul_of_nonneg_right (hB _) hK)
    have := gaussLe_add hr e1 (Le_pderiv hr j hrj (hg a ha))
    rwa [div_eq_inv_mul, ← max_mul_of_nonneg _ _ hK] at this
end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
