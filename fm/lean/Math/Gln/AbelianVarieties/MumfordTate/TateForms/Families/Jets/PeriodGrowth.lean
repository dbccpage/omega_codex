import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.Translation

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

def MultiIndicesDegreeLe₂ (n W : ℕ) : Finset (Fin n →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin n => Finset.range (W + 1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding).filter (fun β => β.degree ≤ W)

theorem mem_multiIndicesDegreeLe {W : ℕ} {β : Fin n →₀ ℕ} : β ∈ MultiIndicesDegreeLe₂ n W ↔ β.degree ≤ W := by
  simp only [MultiIndicesDegreeLe₂, Finset.mem_filter, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range,
    Equiv.coe_toEmbedding]
  refine ⟨fun h => h.2, fun h => ⟨⟨(β : Fin n → ℕ), fun i => Nat.lt_succ_of_le ((Finsupp.le_degree i β).trans h),
    by simp⟩, h⟩⟩

def WeightedTruncatedNorm (n W : ℕ) (L : ℝ) (F : MvPowerSeries (Fin n) ℂ) : ℝ :=
  ∑ β ∈ MultiIndicesDegreeLe₂ n W, ‖MvPowerSeries.coeff β F‖ * L⁻¹ ^ β.degree

theorem weightedTruncatedNorm_add_le {W : ℕ} {L : ℝ} (hL : 0 < L) (F G : MvPowerSeries (Fin n) ℂ) :
    WeightedTruncatedNorm n W L (F + G) ≤ WeightedTruncatedNorm n W L F + WeightedTruncatedNorm n W L G := by
  unfold WeightedTruncatedNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun β _ => ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

theorem weightedTruncatedNorm_mul_le {W : ℕ} {L : ℝ} (hL : 0 < L) (F G : MvPowerSeries (Fin n) ℂ) :
    WeightedTruncatedNorm n W L (F * G) ≤ WeightedTruncatedNorm n W L F * WeightedTruncatedNorm n W L G := by
  classical
  have hx : 0 ≤ L⁻¹ := inv_nonneg.mpr hL.le
  have hh : ∀ p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ), 0 ≤ ‖MvPowerSeries.coeff p.1 F‖ * L⁻¹ ^ p.1.degree *
      (‖MvPowerSeries.coeff p.2 G‖ * L⁻¹ ^ p.2.degree) := fun p => by positivity
  calc WeightedTruncatedNorm n W L (F * G) ≤ ∑ β ∈ MultiIndicesDegreeLe₂ n W, ∑ p ∈ (MultiIndicesDegreeLe₂ n W ×ˢ MultiIndicesDegreeLe₂ n W).filter
        (fun p => p.1 + p.2 ∈ MultiIndicesDegreeLe₂ n W) with p.1 + p.2 = β,
        ‖MvPowerSeries.coeff p.1 F‖ * L⁻¹ ^ p.1.degree * (‖MvPowerSeries.coeff p.2 G‖ * L⁻¹ ^ p.2.degree) := by
        unfold WeightedTruncatedNorm
        refine Finset.sum_le_sum fun β hβ => ?_
        rw [MvPowerSeries.coeff_mul]
        calc ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal β, MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 G‖ * L⁻¹ ^ β.degree
            ≤ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal β, ‖MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 G‖) * L⁻¹ ^ β.degree :=
              mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hx _)
          _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal β, ‖MvPowerSeries.coeff p.1 F‖ * L⁻¹ ^ p.1.degree *
                (‖MvPowerSeries.coeff p.2 G‖ * L⁻¹ ^ p.2.degree) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
              rw [norm_mul, ← hp, map_add, pow_add]; ring
          _ ≤ _ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => hh p)
              rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
              have e : p.1.degree + p.2.degree = β.degree := by rw [← map_add, hp]
              have hb := mem_multiIndicesDegreeLe.mp hβ
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨mem_multiIndicesDegreeLe.mpr (by omega), mem_multiIndicesDegreeLe.mpr (by omega)⟩, by rw [hp]; exact hβ⟩, hp⟩
    _ = ∑ p ∈ (MultiIndicesDegreeLe₂ n W ×ˢ MultiIndicesDegreeLe₂ n W).filter (fun p => p.1 + p.2 ∈ MultiIndicesDegreeLe₂ n W),
        ‖MvPowerSeries.coeff p.1 F‖ * L⁻¹ ^ p.1.degree * (‖MvPowerSeries.coeff p.2 G‖ * L⁻¹ ^ p.2.degree) :=
        Finset.sum_fiberwise_of_maps_to (fun p hp => (Finset.mem_filter.mp hp).2) _
    _ ≤ ∑ p ∈ MultiIndicesDegreeLe₂ n W ×ˢ MultiIndicesDegreeLe₂ n W,
        ‖MvPowerSeries.coeff p.1 F‖ * L⁻¹ ^ p.1.degree * (‖MvPowerSeries.coeff p.2 G‖ * L⁻¹ ^ p.2.degree) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => hh p)
    _ = WeightedTruncatedNorm n W L F * WeightedTruncatedNorm n W L G := by
        rw [Finset.sum_product, WeightedTruncatedNorm, WeightedTruncatedNorm, Finset.sum_mul_sum]

def WeightedTruncatedSeminorm (n W : ℕ) {L : ℝ} (hL : 0 < L) : RingSeminorm (MvPowerSeries (Fin n) ℂ) where
  toFun := WeightedTruncatedNorm n W L
  map_zero' := by simp [WeightedTruncatedNorm]
  add_le' := weightedTruncatedNorm_add_le hL
  neg' := fun F => by simp [WeightedTruncatedNorm]
  mul_le' := weightedTruncatedNorm_mul_le hL

theorem sum_half_pow_degree_le_two_pow (n W : ℕ) : ∑ β ∈ MultiIndicesDegreeLe₂ n W, (1 / 2 : ℝ) ^ β.degree ≤ 2 ^ n := by
  calc ∑ β ∈ MultiIndicesDegreeLe₂ n W, (1 / 2 : ℝ) ^ β.degree
      ≤ ∑ β ∈ (Fintype.piFinset fun _ : Fin n => Finset.range (W + 1)).map
          Finsupp.equivFunOnFinite.symm.toEmbedding, (1 / 2 : ℝ) ^ β.degree :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = ∑ a ∈ Fintype.piFinset fun _ : Fin n => Finset.range (W + 1), ∏ i, (1 / 2 : ℝ) ^ a i := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
        simp
    _ = ∏ _i : Fin n, ∑ k ∈ Finset.range (W + 1), (1 / 2 : ℝ) ^ k := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ _i : Fin n, (2 : ℝ) := by
        gcongr with i
        exact sum_geometric_two_le _
    _ = 2 ^ n := by simp

theorem norm_coeff_le_weightedTruncatedNorm {W : ℕ} {L : ℝ} (hL : 0 < L) (F : MvPowerSeries (Fin n) ℂ) {β : Fin n →₀ ℕ}
    (hβ : β.degree ≤ W) : ‖MvPowerSeries.coeff β F‖ ≤ WeightedTruncatedNorm n W L F * L ^ β.degree := by
  have h1 : ‖MvPowerSeries.coeff β F‖ * L⁻¹ ^ β.degree ≤ WeightedTruncatedNorm n W L F :=
    Finset.single_le_sum (f := fun β => ‖MvPowerSeries.coeff β F‖ * L⁻¹ ^ β.degree)
      (fun _ _ => by positivity) (mem_multiIndicesDegreeLe.mpr hβ)
  calc ‖MvPowerSeries.coeff β F‖ = ‖MvPowerSeries.coeff β F‖ * L⁻¹ ^ β.degree * L ^ β.degree := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hL.ne', one_pow, mul_one]
    _ ≤ WeightedTruncatedNorm n W L F * L ^ β.degree := mul_le_mul_of_nonneg_right h1 (by positivity)

theorem weightedTruncatedNorm_C {W : ℕ} {L : ℝ} (r : ℂ) : WeightedTruncatedNorm n W L (MvPowerSeries.C r) = ‖r‖ := by
  classical
  unfold WeightedTruncatedNorm
  rw [Finset.sum_eq_single 0]
  · simp [MvPowerSeries.coeff_C]
  · intro β _ hβ; simp [MvPowerSeries.coeff_C, hβ]
  · intro h; exact absurd (mem_multiIndicesDegreeLe.mpr (by simp)) h

theorem weightedTruncatedNorm_le_of_growth {W : ℕ} {L : ℝ} (hL : 0 < L) (F : MvPowerSeries (Fin n) ℂ) {H : ℝ} (hH : 0 ≤ H)
    (h2 : 2 * H ≤ L) (hJ : JGr H W F) : WeightedTruncatedNorm n W L F ≤ 2 ^ n * H ∧
      (MvPowerSeries.constantCoeff F = 0 → WeightedTruncatedNorm n W L F * L ≤ 2 ^ (n + 1) * H ^ 2) := by
  have hHx : H * L⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hL]; linarith
  have hHx0 : 0 ≤ H * L⁻¹ := by positivity
  constructor
  · calc WeightedTruncatedNorm n W L F ≤ ∑ β ∈ MultiIndicesDegreeLe₂ n W, H * (1 / 2 : ℝ) ^ β.degree := by
          refine Finset.sum_le_sum fun β hβ => ?_
          calc ‖MvPowerSeries.coeff β F‖ * L⁻¹ ^ β.degree ≤ H ^ (β.degree + 1) * L⁻¹ ^ β.degree :=
                mul_le_mul_of_nonneg_right (hJ β (mem_multiIndicesDegreeLe.mp hβ)) (by positivity)
            _ = H * (H * L⁻¹) ^ β.degree := by ring
            _ ≤ H * (1 / 2) ^ β.degree := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHx0 hHx _) hH
      _ = H * ∑ β ∈ MultiIndicesDegreeLe₂ n W, (1 / 2 : ℝ) ^ β.degree := by rw [Finset.mul_sum]
      _ ≤ H * 2 ^ n := mul_le_mul_of_nonneg_left (sum_half_pow_degree_le_two_pow n W) hH
      _ = 2 ^ n * H := mul_comm _ _
  · intro hc
    calc WeightedTruncatedNorm n W L F * L ≤ ∑ β ∈ MultiIndicesDegreeLe₂ n W, 2 * H ^ 2 * (1 / 2 : ℝ) ^ β.degree := by
          unfold WeightedTruncatedNorm
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun β hβ => ?_
          by_cases hb : β = 0
          · subst hb
            simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
            positivity
          · have hk : β.degree ≠ 0 := fun h => hb ((Finsupp.degree_eq_zero_iff β).mp h)
            obtain ⟨j, hj⟩ : ∃ j, β.degree = j + 1 := ⟨β.degree - 1, by omega⟩
            calc ‖MvPowerSeries.coeff β F‖ * L⁻¹ ^ β.degree * L ≤ H ^ (β.degree + 1) * L⁻¹ ^ β.degree * L := by
                  gcongr; exact hJ β (mem_multiIndicesDegreeLe.mp hβ)
              _ = H ^ 2 * (H * L⁻¹) ^ j * (L⁻¹ * L) := by rw [hj]; ring
              _ = H ^ 2 * (H * L⁻¹) ^ j := by rw [inv_mul_cancel₀ hL.ne', mul_one]
              _ ≤ H ^ 2 * (1 / 2) ^ j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHx0 hHx _) (by positivity)
              _ = 2 * H ^ 2 * (1 / 2 : ℝ) ^ β.degree := by rw [hj]; ring
      _ = 2 * H ^ 2 * ∑ β ∈ MultiIndicesDegreeLe₂ n W, (1 / 2 : ℝ) ^ β.degree := by rw [Finset.mul_sum]
      _ ≤ 2 * H ^ 2 * 2 ^ n := mul_le_mul_of_nonneg_left (sum_half_pow_degree_le_two_pow n W) (by positivity)
      _ = 2 ^ (n + 1) * H ^ 2 := by ring

theorem exists_ringSeminorm_mvPowerSeries_growth (n W : ℕ) {L : ℝ} (hL : 1 ≤ L) : ∃ ν : RingSeminorm (MvPowerSeries (Fin n) ℂ), (∀ r, ν (.C r) = ‖r‖) ∧
    (∀ F (β : Fin n →₀ ℕ), β.degree ≤ W → ‖MvPowerSeries.coeff β F‖ ≤ ν F * L ^ β.degree) ∧ ∀ F (H : ℝ), 0 ≤ H → 2 * H ≤ L → JGr H W F → ν F ≤ 2 ^ n * H ∧
      (MvPowerSeries.constantCoeff F = 0 → ν F * L ≤ 2 ^ (n + 1) * H ^ 2) := by
  have hL0 : 0 < L := by linarith
  exact ⟨WeightedTruncatedSeminorm n W hL0, fun r => weightedTruncatedNorm_C r, fun F β hβ => norm_coeff_le_weightedTruncatedNorm hL0 F hβ,
    fun F H hH h2 hJ => weightedTruncatedNorm_le_of_growth hL0 F hH h2 hJ⟩

theorem JGr.mono {H H' : ℝ} {W} {F : MvPowerSeries (Fin n) ℂ} (h : JGr H W F) (l : H ≤ H') : JGr H' W F := by
  intro β hβ
  have h0 : ‖MvPowerSeries.coeff 0 F‖ ≤ H := by simpa using h 0 (by simp)
  exact (h β hβ).trans (pow_le_pow_left₀ ((norm_nonneg _).trans h0) l _)

theorem exists_jetGrowth_taylorSeries (F : (Fin n → ℂ) → ℂ) (hF : AnalyticAt ℂ F 0) : ∃ H : ℝ, 1 ≤ H ∧ ∀ W, JGr H W (tc F) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hF.eventually_analyticAt
  have hr : 0 < ε / 2 := by positivity
  have han : AnalyticOnNhd ℂ F (Metric.closedBall 0 (ε / 2)) := fun x hx =>
    hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin n → ℂ) (ε / 2)).exists_bound_of_continuousOn han.continuousOn
  have hc := cauchyEstimateWithInverses_holds (Fin n) F (ε / 2) M hr han hM
  refine ⟨max 1 (max M (ε / 2)⁻¹), le_max_left _ _, fun W β _ => ?_⟩
  have hMH : M ≤ max 1 (max M (ε / 2)⁻¹) := (le_max_left _ _).trans (le_max_right _ _)
  have hrH : (ε / 2)⁻¹ ≤ max 1 (max M (ε / 2)⁻¹) := (le_max_right _ _).trans (le_max_right _ _)
  have h1 : 1 ≤ max 1 (max M (ε / 2)⁻¹) := le_max_left _ _
  calc ‖MvPowerSeries.coeff β (tc F)‖ ≤ M / (ε / 2) ^ β.degree := (hc β).1
    _ = M * ((ε / 2)⁻¹) ^ β.degree := by rw [div_eq_mul_inv, inv_pow]
    _ ≤ max 1 (max M (ε / 2)⁻¹) * ((ε / 2)⁻¹) ^ β.degree := mul_le_mul_of_nonneg_right hMH (by positivity)
    _ ≤ max 1 (max M (ε / 2)⁻¹) * (max 1 (max M (ε / 2)⁻¹)) ^ β.degree :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrH _) (by linarith)
    _ = (max 1 (max M (ε / 2)⁻¹)) ^ (β.degree + 1) := by ring

theorem growth_sub_C_constantCoeff {W : ℕ} {H : ℝ} {F : MvPowerSeries (Fin n) ℂ} (hF : JGr H W F) :
    JGr H W (F - MvPowerSeries.C (MvPowerSeries.constantCoeff F)) ∧
      MvPowerSeries.constantCoeff (F - MvPowerSeries.C (MvPowerSeries.constantCoeff F)) = 0 := by
  classical
  refine ⟨fun β hβ => ?_, by simp⟩
  by_cases hb : β = 0
  · subst hb
    simp only [map_sub, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_C,
      sub_self, norm_zero]
    exact (norm_nonneg _).trans (hF 0 hβ)
  · rw [map_sub, MvPowerSeries.coeff_C, if_neg hb, sub_zero]; exact hF β hβ

theorem growth_sum_C_mul {G : Type} [Fintype G] {W : ℕ} {H : ℝ} (hH : 1 ≤ H) (m : G → ℂ)
    (D : G → MvPowerSeries (Fin n) ℂ) (hm : ∀ k, ‖m k‖ ≤ H) (hD : ∀ k, JGr H W (D k)) :
    JGr ((Fintype.card G + 1) * H ^ 2) W (∑ k, MvPowerSeries.C (m k) * D k) := by
  intro β hβ
  rw [map_sum]
  calc ‖∑ k, MvPowerSeries.coeff β (MvPowerSeries.C (m k) * D k)‖
      ≤ ∑ k, ‖MvPowerSeries.coeff β (MvPowerSeries.C (m k) * D k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : G, H * H ^ (β.degree + 1) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [MvPowerSeries.coeff_C_mul, norm_mul]
        exact mul_le_mul (hm k) (hD k β hβ) (norm_nonneg _) (by linarith)
    _ = Fintype.card G * H ^ (β.degree + 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ (Fintype.card G + 1) ^ (β.degree + 1) * (H ^ 2) ^ (β.degree + 1) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · calc (Fintype.card G : ℝ) ≤ Fintype.card G + 1 := by linarith
            _ ≤ _ := le_self_pow₀ (by linarith [(Nat.cast_nonneg (Fintype.card G) : (0 : ℝ) ≤ _)]) (by omega)
        · rw [← pow_mul]; exact pow_le_pow_right₀ hH (by omega)
    _ = ((Fintype.card G + 1) * H ^ 2) ^ (β.degree + 1) := by rw [mul_pow]

theorem isUnit_and_jetGrowth_inv {G : Type} [Fintype G] [DecidableEq G] (B : Matrix G G (MvPowerSeries (Fin n) ℂ)) (M : Matrix G G ℂ) {H : ℝ} (W : ℕ) (hH : 1 ≤ H)
    (hM : M * B.map MvPowerSeries.constantCoeff = 1) (bM : ∀ i j, ‖M i j‖ ≤ H) (bB : ∀ i j, JGr H W (B i j)) :
    IsUnit B ∧ ∀ i j, JGr ((2 ^ (n + 2) * (Fintype.card G + 1) * H) ^ 4) W (B⁻¹ i j) := by
  classical
  have hdet : IsUnit (B.map MvPowerSeries.constantCoeff).det := by
    have h := congrArg Matrix.det hM
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at h; exact zero_ne_one h
  have hBu : IsUnit B.det := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]; exact hdet
  refine ⟨(Matrix.isUnit_iff_isUnit_det (A := B)).mpr hBu, ?_⟩
  intro i j
  have hc0 : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  set c : ℝ := (Fintype.card G : ℝ) with hc
  set A : ℝ := 2 ^ (n + 1) * (c + 1) ^ 2 * H ^ 4 with hA
  have hA0 : 0 < A := by positivity
  set L : ℝ := 2 * (c + 1) * A with hL
  have hL0 : 0 < L := by positivity
  set ν := WeightedTruncatedSeminorm n W hL0 with hνd
  have hν : ∀ F, ν F = WeightedTruncatedNorm n W L F := fun _ => rfl
  have hν0 : ∀ F, 0 ≤ ν F := fun F => apply_nonneg ν F
  set Mc : Matrix G G (MvPowerSeries (Fin n) ℂ) := M.map MvPowerSeries.C with hMc
  set B₀c : Matrix G G (MvPowerSeries (Fin n) ℂ) := (B.map MvPowerSeries.constantCoeff).map MvPowerSeries.C with hB₀c
  have hMB : Mc * B₀c = 1 := by
    rw [hMc, hB₀c, ← Matrix.map_mul, hM, Matrix.map_one _ (map_zero _) (map_one _)]
  have hInv : B⁻¹ = Mc - (Mc * (B - B₀c)) * B⁻¹ := by
    have h1 : Mc = B⁻¹ + (Mc * (B - B₀c)) * B⁻¹ := by
      calc Mc = Mc * (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv (A := B) hBu, Matrix.mul_one]
        _ = (Mc * B) * B⁻¹ := by rw [Matrix.mul_assoc]
        _ = B⁻¹ + (Mc * (B - B₀c)) * B⁻¹ := by
          rw [Matrix.mul_sub, hMB, Matrix.sub_mul, Matrix.one_mul]; abel
    exact eq_sub_of_add_eq h1.symm
  have hEe : ∀ i l, (Mc * (B - B₀c)) i l =
      ∑ k, MvPowerSeries.C (M i k) * (B k l - MvPowerSeries.C (MvPowerSeries.constantCoeff (B k l))) := by
    intro i l
    simp only [hMc, hB₀c, Matrix.mul_apply, Matrix.map_apply, Matrix.sub_apply]
  have hEg : ∀ i l, JGr ((c + 1) * H ^ 2) W ((Mc * (B - B₀c)) i l) := fun i l => by
    rw [hEe]; exact growth_sum_C_mul hH (fun k => M i k) _ (fun k => bM i k) (fun k => (growth_sub_C_constantCoeff (bB k l)).1)
  have hE0 : ∀ i l, MvPowerSeries.constantCoeff ((Mc * (B - B₀c)) i l) = 0 := fun i l => by
    rw [hEe, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_mul, (growth_sub_C_constantCoeff (bB k l)).2, mul_zero]
  have hHA : H ^ 2 ≤ A := by
    rw [hA]
    calc H ^ 2 = 1 * 1 * H ^ 2 := by ring
      _ ≤ 2 ^ (n + 1) * (c + 1) ^ 2 * H ^ 4 :=
        mul_le_mul (mul_le_mul (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith)) zero_le_one (by positivity))
          (pow_le_pow_right₀ hH (by norm_num)) (by positivity) (by positivity)
  have h2HE : 2 * ((c + 1) * H ^ 2) ≤ L := by
    calc 2 * ((c + 1) * H ^ 2) = 2 * (c + 1) * H ^ 2 := by ring
      _ ≤ 2 * (c + 1) * A := mul_le_mul_of_nonneg_left hHA (by positivity)
  have hνE : ∀ i l, 2 * (c + 1) * ν ((Mc * (B - B₀c)) i l) ≤ 1 := fun i l => by
    have h := (weightedTruncatedNorm_le_of_growth hL0 _ (by positivity) h2HE (hEg i l)).2 (hE0 i l)
    have e : 2 ^ (n + 1) * ((c + 1) * H ^ 2) ^ 2 = A := by rw [hA]; ring
    rw [e] at h
    have h' : (2 * (c + 1) * WeightedTruncatedNorm n W L ((Mc * (B - B₀c)) i l)) * A ≤ 1 * A := by
      calc _ = WeightedTruncatedNorm n W L ((Mc * (B - B₀c)) i l) * L := by rw [hL]; ring
        _ ≤ A := h
        _ = 1 * A := (one_mul A).symm
    exact le_of_mul_le_mul_right h' hA0
  have hrow : ∀ i j, ν (B⁻¹ i j) ≤ H + ∑ l, ν ((Mc * (B - B₀c)) i l) * ν (B⁻¹ l j) := by
    intro i j
    have e1 : B⁻¹ i j = Mc i j - ∑ l, (Mc * (B - B₀c)) i l * B⁻¹ l j := by
      conv_lhs => rw [hInv]
      simp only [Matrix.sub_apply, Matrix.mul_apply]
    rw [e1, sub_eq_add_neg]
    calc ν (Mc i j + -∑ l, (Mc * (B - B₀c)) i l * B⁻¹ l j)
        ≤ ν (Mc i j) + ν (-∑ l, (Mc * (B - B₀c)) i l * B⁻¹ l j) := map_add_le_add ν _ _
      _ = ν (Mc i j) + ν (∑ l, (Mc * (B - B₀c)) i l * B⁻¹ l j) := by rw [map_neg_eq_map]
      _ ≤ H + ∑ l, ν ((Mc * (B - B₀c)) i l) * ν (B⁻¹ l j) := by
        refine add_le_add ?_ ?_
        · rw [hν, hMc, Matrix.map_apply, weightedTruncatedNorm_C]; exact bM i j
        · exact (Finset.le_sum_of_subadditive (⇑ν) (map_zero ν).le (map_add_le_add ν) _ _).trans
            (Finset.sum_le_sum fun l _ => map_mul_le_mul ν _ _)
  haveI : Nonempty G := ⟨i⟩
  obtain ⟨p₀, hp₀⟩ := Finite.exists_max (fun p : G × G => ν (B⁻¹ p.1 p.2))
  have hm : ν (B⁻¹ p₀.1 p₀.2) ≤ 2 * H := by
    have h := hrow p₀.1 p₀.2
    have hs : ∑ l, ν ((Mc * (B - B₀c)) p₀.1 l) * ν (B⁻¹ l p₀.2) ≤
        ∑ _l : G, 1 / (2 * (c + 1)) * ν (B⁻¹ p₀.1 p₀.2) := by
      refine Finset.sum_le_sum fun l _ => mul_le_mul ?_ (hp₀ (l, p₀.2)) (hν0 _) (by positivity)
      rw [le_div_iff₀ (by positivity)]; linarith [hνE p₀.1 l]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hc] at hs
    have hcc : c * (1 / (2 * (c + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hm0 := hν0 (B⁻¹ p₀.1 p₀.2)
    have hq := mul_le_mul_of_nonneg_right hcc hm0
    nlinarith [h, hs, hq]
  have hmax : WeightedTruncatedNorm n W L (B⁻¹ i j) ≤ 2 * H := (hp₀ (i, j)).trans hm
  intro β hβ
  have h1 : (1 : ℝ) ≤ 2 ^ (n + 2) := one_le_pow₀ (by norm_num)
  have hX1 : 1 ≤ 2 ^ (n + 2) * (c + 1) * H :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 (by linarith)) hH
  have h2H : 2 * H ≤ (2 ^ (n + 2) * (c + 1) * H) ^ 4 := by
    have h22 : (2 : ℝ) ≤ 2 ^ (n + 2) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc 2 * H = 2 * 1 * H := by ring
      _ ≤ 2 ^ (n + 2) * (c + 1) * H :=
        mul_le_mul_of_nonneg_right (mul_le_mul h22 (by linarith) zero_le_one (by positivity)) (by linarith)
      _ ≤ _ := le_self_pow₀ hX1 (by norm_num)
  have hLX : L ≤ (2 ^ (n + 2) * (c + 1) * H) ^ 4 := by
    have e1 : L = 2 ^ (n + 2) * (c + 1) ^ 3 * H ^ 4 := by rw [hL, hA]; ring
    have e2 : (2 ^ (n + 2) * (c + 1) * H) ^ 4 = (2 ^ (n + 2)) ^ 4 * (c + 1) ^ 4 * H ^ 4 := by ring
    rw [e1, e2]
    exact mul_le_mul (mul_le_mul (le_self_pow₀ h1 (by norm_num)) (pow_le_pow_right₀ (by linarith) (by norm_num))
      (by positivity) (by positivity)) le_rfl (by positivity) (by positivity)
  calc ‖MvPowerSeries.coeff β (B⁻¹ i j)‖ ≤ WeightedTruncatedNorm n W L (B⁻¹ i j) * L ^ β.degree := norm_coeff_le_weightedTruncatedNorm hL0 _ hβ
    _ ≤ 2 * H * L ^ β.degree := mul_le_mul_of_nonneg_right hmax (by positivity)
    _ ≤ (2 ^ (n + 2) * (c + 1) * H) ^ 4 * ((2 ^ (n + 2) * (c + 1) * H) ^ 4) ^ β.degree :=
        mul_le_mul h2H (pow_le_pow_left₀ hL0.le hLX _) (by positivity) (by positivity)
    _ = ((2 ^ (n + 2) * (c + 1) * H) ^ 4) ^ (β.degree + 1) := by ring

theorem per_gr (h : Φ.Fam l) (z : Φ.T) (Ω : Mx g (MvPowerSeries (Fin n) ℂ)) (e : ∀ a a', Ω a a' = Φ.ser z fun τ => 2 * Real.pi * I * Φ.per τ a a') :
    IsUnit Ω ∧ ∃ H : ℝ, 1 ≤ H ∧ ∀ W a a', JGr H W (Ω a a') ∧ JGr H W (Ω⁻¹ a a') := by
  classical
  have hz := h.chart.2 z z.2
  have han : ∀ a a', AnalyticAt ℂ ((fun τ => 2 * Real.pi * I * Φ.per τ a a') ∘ Φ.sec z) 0 := fun a a' => by
    refine AnalyticAt.comp ?_ hz.1
    rw [hz.2.1]
    exact analyticAt_const.mul (h.an.2.1 a a' z z.2)
  choose Hf hHf1 hHfJ using fun a a' => exists_jetGrowth_taylorSeries _ (han a a')
  have hΩ₀ : Ω.map MvPowerSeries.constantCoeff = ((2 * Real.pi * I : ℂ) • Φ.per z) := by
    ext a a'
    simp only [Matrix.map_apply, e, Raw.ser, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, taylorCoeff_zero₄,
      Function.comp_apply, hz.2.1, Matrix.smul_apply, smul_eq_mul]
  have hdet := isUnit_det_smul_periodMatrix h z.2
  rw [← hΩ₀] at hdet
  have hM : (Ω.map MvPowerSeries.constantCoeff)⁻¹ * Ω.map MvPowerSeries.constantCoeff = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  have hle : ∀ (f : Fin (g + g) → Fin (g + g) → ℝ), (∀ a a', 0 ≤ f a a') → ∀ a a', f a a' ≤ ∑ x, ∑ y, f x y :=
    fun f hf a a' => (Finset.single_le_sum (f := fun y => f a y) (fun y _ => hf a y) (Finset.mem_univ a')).trans
      (Finset.single_le_sum (f := fun x => ∑ y, f x y) (fun x _ => Finset.sum_nonneg fun y _ => hf x y)
        (Finset.mem_univ a))
  have hHf0 : ∀ a a', 0 ≤ Hf a a' := fun a a' => by linarith [hHf1 a a']
  have hS1 := hle Hf hHf0
  have hS2 := hle (fun a a' => ‖(Ω.map MvPowerSeries.constantCoeff)⁻¹ a a'‖) (fun _ _ => norm_nonneg _)
  have hS10 : 0 ≤ ∑ a, ∑ a', Hf a a' := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun a' _ => hHf0 a a'
  have hS20 : 0 ≤ ∑ a, ∑ a', ‖(Ω.map MvPowerSeries.constantCoeff)⁻¹ a a'‖ :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun a' _ => norm_nonneg _
  set H₃ : ℝ := 1 + (∑ a, ∑ a', Hf a a') + ∑ a, ∑ a', ‖(Ω.map MvPowerSeries.constantCoeff)⁻¹ a a'‖ with hH₃
  have hH3 : 1 ≤ H₃ := by linarith
  have hΩg : ∀ W a a', JGr H₃ W (Ω a a') := fun W a a' => by
    rw [e]; exact (hHfJ a a' W).mono (by linarith [hS1 a a'])
  have hMg : ∀ a a', ‖(Ω.map MvPowerSeries.constantCoeff)⁻¹ a a'‖ ≤ H₃ := fun a a' => by
    linarith [hS2 a a']
  have hj := fun W => isUnit_and_jetGrowth_inv Ω _ W hH3 hM hMg (hΩg W)
  have hX0 : 0 ≤ (2 ^ (n + 2) * ((Fintype.card (Fin (g + g)) : ℝ) + 1) * H₃) ^ 4 := by positivity
  refine ⟨(hj 0).1, H₃ + (2 ^ (n + 2) * ((Fintype.card (Fin (g + g)) : ℝ) + 1) * H₃) ^ 4, by linarith,
    fun W a a' => ⟨(hΩg W a a').mono (by linarith), ((hj W).2 a a').mono (by linarith)⟩⟩
end MumfordTateTateForms.LU
