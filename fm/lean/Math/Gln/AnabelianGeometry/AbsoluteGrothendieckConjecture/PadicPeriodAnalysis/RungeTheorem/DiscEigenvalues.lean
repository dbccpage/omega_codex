import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.DiscIdempotentAction

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem

open Polynomial Filter Topology

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → K} {μ : ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace K V] {na : V →L[K] V} {C : ℝ}

theorem aeval_X_sub_pow (c : K) (k : ℕ) :
    aeval na ((X - Polynomial.C c) ^ k) = (na - algebraMap K (V →L[K] V) c) ^ k := by
  simp [map_pow, map_sub]

theorem eq_zero_of_geom {a : V} {B r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ k : ℕ, ‖a‖ ≤ B * r ^ k) : a = 0 := by
  have ht : Tendsto (fun k : ℕ => B * r ^ k) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul B
    rwa [mul_zero] at this
  have : ‖a‖ ≤ 0 := ge_of_tendsto' ht h
  exact norm_le_zero_iff.1 this

section acts

variable (hμ : 0 < μ) (hdisj : ∀ i j, i ≠ j → μ < ‖γ i - γ j‖) (hC : 0 ≤ C)
  (hAct : ∀ (P : K[X]) (M : ℝ), 0 ≤ M → (∀ j, discGaussNorm (γ j) μ P ≤ M) → ‖aeval na P‖ ≤ C * M)
  {E : ι → ℕ → K[X]}
  (hE : ∀ i (ε : ℝ), 0 < ε → ∃ N, ∀ k ≥ N, ∀ j,
    discGaussNorm (γ j) μ (E i k - if i = j then 1 else 0) ≤ ε)
  [CompleteSpace V] {e : ι → V →L[K] V}
  (he : ∀ i, Tendsto (fun k => aeval na (E i k)) atTop (𝓝 (e i)))
include hμ hC hAct hE he

theorem e_pow_bound (i : ι) (k : ℕ) :
    ‖e i * (na - algebraMap K (V →L[K] V) (γ i)) ^ k‖ ≤ C * μ ^ k := by
  have h := norm_discIdempotent_mul_aeval_le hμ hC hAct hE he i ((X - Polynomial.C (γ i)) ^ k)
  rwa [aeval_X_sub_pow, discGaussNorm_pow hμ, discGaussNorm_X_sub_self hμ] at h

theorem range_mp (i : ι) (v : V) (hv : v ∈ Set.range (e i)) (s : ℝ) (hs : μ < s) :
    ∃ B : ℝ, ∀ k : ℕ, ‖((na - algebraMap K (V →L[K] V) (γ i)) ^ k) v‖ ≤ B * s ^ k := by
  obtain ⟨w, rfl⟩ := hv
  refine ⟨C * ‖w‖, fun k => ?_⟩
  have hcomm := discIdempotent_mul_aeval_comm hμ hC hAct hE he i ((X - Polynomial.C (γ i)) ^ k)
  rw [aeval_X_sub_pow] at hcomm
  have : ((na - algebraMap K (V →L[K] V) (γ i)) ^ k) (e i w) =
      (e i * (na - algebraMap K (V →L[K] V) (γ i)) ^ k) w := by
    rw [hcomm, ContinuousLinearMap.mul_apply]
  rw [this]
  calc ‖(e i * (na - algebraMap K (V →L[K] V) (γ i)) ^ k) w‖
      ≤ ‖e i * (na - algebraMap K (V →L[K] V) (γ i)) ^ k‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * μ ^ k * ‖w‖ := by gcongr; exact e_pow_bound hμ hC hAct hE he i k
    _ ≤ C * s ^ k * ‖w‖ := by gcongr
    _ = C * ‖w‖ * s ^ k := by ring

theorem v_eq_sum (v : V) : v = ∑ j, e j v := by
  have h := congrArg (fun A : V →L[K] V => A v) (sum_discIdempotent_eq_one hμ hC hAct hE he)
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.one_apply] at h
  exact h.symm

include hdisj in
theorem discIdempotent_apply_eq_zero_of_growth (i j : ι) (hij : j ≠ i) (v : V)
    (hv : ∀ s : ℝ, μ < s → ∃ B : ℝ, ∀ k : ℕ,
      ‖((na - algebraMap K (V →L[K] V) (γ i)) ^ k) v‖ ≤ B * s ^ k) : e j v = 0 := by
  set c : K := γ j - γ i with hc
  set d : ℝ := ‖c‖ with hd
  have hμd : μ < d := hdisj j i hij
  have hd0 : 0 < d := hμ.trans hμd
  have hc0 : c ≠ 0 := by intro h; rw [hd, h, norm_zero] at hd0; exact lt_irrefl _ hd0
  set s : ℝ := (μ + d) / 2 with hs
  have hμs : μ < s := by rw [hs]; linarith
  have hsd : s < d := by rw [hs]; linarith
  obtain ⟨B, hB⟩ := hv s hμs
  have hB0 : 0 ≤ B := by
    have := hB 0
    simp only [pow_zero, mul_one, ContinuousLinearMap.one_apply] at this
    exact (norm_nonneg _).trans this
  set w : K[X] := Polynomial.C c⁻¹ * (X - Polynomial.C (γ j)) with hw
  have hwj : discGaussNorm (γ j) μ w = μ / d := by
    rw [hw, discGaussNorm_mul₂ hμ, discGaussNorm_C hμ, discGaussNorm_X_sub_self hμ, norm_inv, ← hd,
      inv_mul_eq_div]
  have hμd1 : μ / d ≤ 1 := (div_le_one hd0).2 hμd.le
  have hlin : X - Polynomial.C (γ i) = Polynomial.C c * (1 + w) := by
    rw [hw, mul_add, mul_one, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc0,
      Polynomial.C_1, one_mul, hc, Polynomial.C_sub]
    ring
  have hbound : ∀ k : ℕ, ‖e j v‖ ≤ (C * ‖v‖ + C * B) * (max (μ / d) (s / d)) ^ k := by
    intro k
    set H : K[X] := Polynomial.C c⁻¹ * ∑ n ∈ Finset.range k, (-w) ^ n with hH
    have hXH : (X - Polynomial.C (γ i)) * H = 1 - (-w) ^ k := by
      rw [hlin, hH]
      calc Polynomial.C c * (1 + w) * (Polynomial.C c⁻¹ * ∑ n ∈ Finset.range k, (-w) ^ n)
          = (Polynomial.C c * Polynomial.C c⁻¹) * ((1 - (-w)) * ∑ n ∈ Finset.range k, (-w) ^ n) := by
            ring
        _ = 1 - (-w) ^ k := by
            rw [← Polynomial.C_mul, mul_inv_cancel₀ hc0, Polynomial.C_1, one_mul, mul_neg_geom_sum]
    set Z : K[X] := (X - Polynomial.C (γ i)) ^ k * H ^ k with hZ
    have hZ' : Z = (1 - (-w) ^ k) ^ k := by rw [hZ, ← mul_pow, hXH]
    have hZj : discGaussNorm (γ j) μ (1 - Z) ≤ (μ / d) ^ k := by
      rw [show 1 - Z = -(Z - 1) by ring, discGaussNorm_neg₂ hμ, hZ']
      refine discGaussNorm_pow_sub_one hμ _ _ (by positivity) (pow_le_one₀ (by positivity) hμd1) ?_ k
      rw [show 1 - (-w) ^ k - 1 = -((-w) ^ k) by ring, discGaussNorm_neg₂ hμ, discGaussNorm_pow hμ,
        discGaussNorm_neg₂ hμ, hwj]
    have hHj : discGaussNorm (γ j) μ (H ^ k) ≤ (d⁻¹) ^ k := by
      rw [discGaussNorm_pow hμ]
      refine pow_le_pow_left₀ (discGaussNorm_nonneg₃ hμ _ _) ?_ k
      rw [hH, discGaussNorm_mul₂ hμ, discGaussNorm_C hμ, norm_inv, ← hd]
      have : discGaussNorm (γ j) μ (∑ n ∈ Finset.range k, (-w) ^ n) ≤ 1 :=
        discGaussNorm_sum hμ _ _ _ zero_le_one fun n _ => by
          rw [discGaussNorm_pow hμ, discGaussNorm_neg₂ hμ, hwj]
          exact pow_le_one₀ (by positivity) hμd1
      calc d⁻¹ * discGaussNorm (γ j) μ (∑ n ∈ Finset.range k, (-w) ^ n) ≤ d⁻¹ * 1 := by gcongr
        _ = d⁻¹ := mul_one _
    have hsplit : e j v = (e j * aeval na (1 - Z)) v +
        (e j * aeval na (H ^ k)) (((na - algebraMap K (V →L[K] V) (γ i)) ^ k) v) := by
      have hpoly : (1 : K[X]) = (1 - Z) + H ^ k * (X - Polynomial.C (γ i)) ^ k := by
        rw [hZ]; ring
      have := congrArg (fun P => (e j * aeval na P) v) hpoly
      simp only [map_one, mul_one, map_add, map_mul, mul_add, ContinuousLinearMap.add_apply,
        aeval_X_sub_pow] at this
      rw [this]
      simp only [ContinuousLinearMap.mul_apply]
    have h1 := norm_discIdempotent_mul_aeval_le hμ hC hAct hE he j (1 - Z)
    have h2 := norm_discIdempotent_mul_aeval_le hμ hC hAct hE he j (H ^ k)
    set r := max (μ / d) (s / d)
    have hr1 : (μ / d) ^ k ≤ r ^ k := pow_le_pow_left₀ (by positivity) (le_max_left _ _) k
    have hr2 : (s / d) ^ k ≤ r ^ k := pow_le_pow_left₀ (by positivity) (le_max_right _ _) k
    rw [hsplit]
    calc ‖(e j * aeval na (1 - Z)) v +
          (e j * aeval na (H ^ k)) (((na - algebraMap K (V →L[K] V) (γ i)) ^ k) v)‖
        ≤ ‖e j * aeval na (1 - Z)‖ * ‖v‖ + ‖e j * aeval na (H ^ k)‖ *
          ‖((na - algebraMap K (V →L[K] V) (γ i)) ^ k) v‖ :=
          (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
            (ContinuousLinearMap.le_opNorm _ _))
      _ ≤ C * (μ / d) ^ k * ‖v‖ + C * (d⁻¹) ^ k * (B * s ^ k) := by
          gcongr
          · exact h1.trans (by gcongr)
          · exact h2.trans (by gcongr)
          · exact hB k
      _ = C * ‖v‖ * (μ / d) ^ k + C * B * (s / d) ^ k := by
          rw [div_pow μ d k, div_pow s d k, inv_pow]; ring
      _ ≤ C * ‖v‖ * r ^ k + C * B * r ^ k := by gcongr
      _ = (C * ‖v‖ + C * B) * r ^ k := by ring
  refine eq_zero_of_geom (le_max_of_le_left (by positivity))
    (max_lt ((div_lt_one hd0).2 hμd) ((div_lt_one hd0).2 hsd)) hbound

include hdisj in
theorem range_mpr (i : ι) (v : V)
    (hv : ∀ s : ℝ, μ < s → ∃ B : ℝ, ∀ k : ℕ,
      ‖((na - algebraMap K (V →L[K] V) (γ i)) ^ k) v‖ ≤ B * s ^ k) : v ∈ Set.range (e i) := by
  refine ⟨v, ?_⟩
  conv_rhs => rw [v_eq_sum hμ hC hAct hE he v]
  rw [Finset.sum_eq_single i (fun j _ hj => discIdempotent_apply_eq_zero_of_growth hμ hdisj hC hAct hE he i j hj v hv)
    (fun h => absurd (Finset.mem_univ i) h)]

theorem exists_norm_eigenvalue_sub_center_le (l : K) (v : V) (hv0 : v ≠ 0) (hv : na v = l • v) : ∃ j, ‖l - γ j‖ ≤ μ := by
  by_contra hcon
  push Not at hcon
  apply hv0
  rw [v_eq_sum hμ hC hAct hE he v]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hpow : ∀ k : ℕ, ((na - algebraMap K (V →L[K] V) (γ j)) ^ k) v = (l - γ j) ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, ContinuousLinearMap.sub_apply,
        hv, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply, ← sub_smul, smul_smul, pow_succ]
  set t := ‖l - γ j‖ with ht
  have ht0 : 0 < t := hμ.trans (hcon j)
  refine eq_zero_of_geom (B := C * ‖v‖) (r := μ / t) (by positivity)
    ((div_lt_one ht0).2 (hcon j)) fun k => ?_
  have h1 := e_pow_bound hμ hC hAct hE he j k
  have h2 : (e j * (na - algebraMap K (V →L[K] V) (γ j)) ^ k) v = (l - γ j) ^ k • e j v := by
    rw [ContinuousLinearMap.mul_apply, hpow, map_smul]
  have h3 : t ^ k * ‖e j v‖ ≤ C * μ ^ k * ‖v‖ := by
    calc t ^ k * ‖e j v‖ = ‖(e j * (na - algebraMap K (V →L[K] V) (γ j)) ^ k) v‖ := by
          rw [h2, norm_smul, norm_pow]
      _ ≤ ‖e j * (na - algebraMap K (V →L[K] V) (γ j)) ^ k‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * μ ^ k * ‖v‖ := by gcongr
  have htk : 0 < t ^ k := pow_pos ht0 k
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ htk]
  nlinarith [norm_nonneg (e j v)]

end acts

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem
