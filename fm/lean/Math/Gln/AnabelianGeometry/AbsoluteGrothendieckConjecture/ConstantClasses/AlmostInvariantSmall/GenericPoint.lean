import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostInvariantSmall.Evaluation
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.ConstantClassPlane.AlmostInvariantSmall₂

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.R AbsoluteGrothendieck.UniformSenBounds.Core MvPowerSeries Filter Topology Matrix

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

theorem norm_det_le_one_of_entries₂ {J : ℕ} (M : Matrix (Fin J) (Fin J) K) (hM : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun σ _ => ?_)
  have hp : ‖∏ i, M (σ i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hM _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact hp
  · rw [h, Units.neg_smul, one_smul, norm_neg]; exact hp

theorem norm_le_of_vandermonde_mulVec_le {J : ℕ} (y : Fin J → K) (hy : ∀ i, ‖y i‖ ≤ 1) (hd : ∀ i j, i ≠ j → ‖y i - y j‖ = 1)
    (a : Fin J → K) {B : ℝ} (hB : 0 ≤ B) (hv : ∀ i, ‖(vandermonde y *ᵥ a) i‖ ≤ B) (j : Fin J) :
    ‖a j‖ ≤ B := by
  set V := vandermonde y with hV
  have hdet : ‖V.det‖ = 1 := by
    rw [hV, det_vandermonde, norm_prod]
    refine Finset.prod_eq_one (fun i _ => ?_)
    rw [norm_prod]
    refine Finset.prod_eq_one (fun k hk => ?_)
    exact hd k i (ne_of_gt (Finset.mem_Ioi.mp hk))
  have hdet0 : V.det ≠ 0 := by intro h; rw [h, norm_zero] at hdet; exact zero_ne_one hdet
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet0
  have ha : a = V⁻¹ *ᵥ (V *ᵥ a) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  have hadj : ∀ k i, ‖V.adjugate k i‖ ≤ 1 := by
    intro k i
    rw [Matrix.adjugate_apply]
    refine norm_det_le_one_of_entries₂ _ (fun u w => ?_)
    by_cases hu : u = i
    · subst hu
      rw [Matrix.updateRow_self]
      by_cases hw : w = k
      · subst hw; simp
      · simp [Pi.single_apply, hw]
    · rw [Matrix.updateRow_ne hu, hV, vandermonde_apply, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hy u)
  rw [ha, Matrix.inv_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv, norm_inv,
    hdet, inv_one, one_mul, Matrix.mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB (fun i _ => ?_)
  rw [norm_mul]
  calc ‖V.adjugate j i‖ * ‖(V *ᵥ a) i‖ ≤ 1 * B := mul_le_mul (hadj j i) (hv i) (norm_nonneg _) zero_le_one
    _ = B := one_mul B

theorem exists_le_norm_tsum_mul_pow {a : ℕ → K} (ha : Tendsto a cofinite (𝓝 0)) {A : ℝ} (hA : 0 < A)
    {j0 : ℕ} (hj0 : ‖a j0‖ = A) {y : ℕ → K} (hy : ∀ l, ‖y l‖ ≤ 1)
    (hd : ∀ k l, k ≠ l → ‖y k - y l‖ = 1) : ∃ l, A ≤ ‖∑' j, a j * y l ^ j‖ := by
  have han : Tendsto (fun j => ‖a j‖) cofinite (𝓝 0) := by simpa using ha.norm
  have hev := han.eventually (gt_mem_nhds (show (0 : ℝ) < A / 2 by linarith))
  rw [Nat.cofinite_eq_atTop, eventually_atTop] at hev
  obtain ⟨J, hJ⟩ := hev
  have hj0J : j0 < J := by
    by_contra h
    have := hJ j0 (not_lt.mp h)
    rw [hj0] at this; linarith
  have hhead : ∃ l : Fin J, A ≤ ‖∑ j : Fin J, a j * y l ^ (j : ℕ)‖ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨l0, -, hl0⟩ := Finset.exists_max_image Finset.univ
      (fun l : Fin J => ‖∑ j : Fin J, a j * y l ^ (j : ℕ)‖) ⟨⟨j0, hj0J⟩, Finset.mem_univ _⟩
    have h1 := norm_le_of_vandermonde_mulVec_le (fun l : Fin J => y l) (fun l => hy l)
      (fun i j hij => hd i j (fun h => hij (Fin.ext h))) (fun j : Fin J => a j)
      (B := ‖∑ j : Fin J, a j * y l0 ^ (j : ℕ)‖) (norm_nonneg _) (fun i => by
        refine le_trans (le_of_eq ?_) (hl0 i (Finset.mem_univ _))
        congr 1
        simp only [Matrix.mulVec, dotProduct, vandermonde_apply]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _) ⟨j0, hj0J⟩
    have h2 := hcon l0
    simp only [hj0] at h1
    linarith
  obtain ⟨l, hl⟩ := hhead
  refine ⟨l, ?_⟩
  have hb : ∀ j, ‖a j * y l ^ j‖ ≤ ‖a j‖ := fun j => by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hy l))
  have hs : Summable fun j => a j * y l ^ j :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm hb han)
  rw [← hs.sum_add_tsum_nat_add J, Finset.sum_range]
  have htail : ‖∑' j, a (j + J) * y l ^ (j + J)‖ ≤ A / 2 :=
    IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by linarith)
      fun j => (hb _).trans (hJ _ (Nat.le_add_left _ _)).le
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt (by linarith))]
  exact le_max_of_le_left hl

theorem exists_eq_iSup_of_tendsto_cofinite {α : Type*} {F : α → ℝ} (hF : Tendsto F cofinite (𝓝 0)) (hpos : 0 < ⨆ q, F q) :
    ∃ q, F q = ⨆ q, F q := by
  have hne : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Real.iSup_of_isEmpty] at hpos; exact lt_irrefl _ hpos
  have hbdd : BddAbove (Set.range F) := hF.bddAbove_range_of_cofinite
  obtain ⟨q1, hq1⟩ := exists_lt_of_lt_ciSup (show (⨆ q, F q) / 2 < ⨆ q, F q by linarith)
  have hfin : {q | (⨆ q, F q) / 2 ≤ F q}.Finite := by
    have := hF.eventually (gt_mem_nhds (show (0 : ℝ) < (⨆ q, F q) / 2 by linarith))
    simpa only [eventually_cofinite, not_lt] using this
  obtain ⟨q, -, hmax⟩ := Set.exists_max_image _ F hfin ⟨q1, hq1.le⟩
  refine ⟨q, le_antisymm (le_ciSup hbdd q) (ciSup_le fun q' => ?_)⟩
  by_cases h : (⨆ q, F q) / 2 ≤ F q'
  · exact hmax q' h
  · have := hmax q1 hq1.le
    linarith [not_le.mp h]

variable {r ρ : ℝ}

theorem exists_gaussNorm_le_restrictScaledAtY (hr : 0 < r) (hρ : 0 < ρ) {cs d : K} (hc : ‖cs‖ = r) (hdn : ‖d‖ = ρ) {y : ℕ → K}
    (hy : ∀ l, ‖y l‖ = 1) (hd : ∀ k l, k ≠ l → ‖y k - y l‖ = 1) {f : IteratedPowerSeries K} (hf : T2 r ρ f)
    (h0 : 0 < g2 r ρ f) :
    ∃ l, g2 r ρ f ≤ polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (restrictScaledAtY cs (d * y l) f) := by
  obtain ⟨⟨i0, j0⟩, hq⟩ := exists_eq_iSup_of_tendsto_cofinite hf h0
  have hq' : ‖co f i0 j0‖ * r ^ i0 * ρ ^ j0 = g2 r ρ f := hq
  have hri : 0 < r ^ i0 := pow_pos hr i0
  obtain ⟨l, hl⟩ := exists_le_norm_tsum_mul_pow (tendsto_planeCoeff_mul_pow_zero hr hρ hdn.le hf i0) (A := g2 r ρ f / r ^ i0)
    (div_pos h0 hri) (j0 := j0) (by
      rw [norm_mul, norm_pow, hdn, eq_div_iff hri.ne', ← hq']; ring) (fun l => (hy l).le) hd
  refine ⟨l, ?_⟩
  have hT := restrictScaledAtY_tate hr hρ hc (y0 := d * y l) (by rw [norm_mul, hdn, hy, mul_one]) hf
  refine le_trans ?_ (norm_coeff_le_polyradiusGaussNorm_one hT (Finsupp.single 0 i0))
  rw [coeff_restrictScaledAtY, Finsupp.single_eq_same, norm_mul, norm_pow, hc]
  have e : ∀ j, co f i0 j * (d * y l) ^ j = co f i0 j * d ^ j * y l ^ j := fun j => by ring
  simp only [e]
  rw [div_le_iff₀ hri, mul_comm] at hl
  exact hl

end

end AbsoluteGrothendieck.ConstantClassPlane.AlmostInvariantSmall₂
