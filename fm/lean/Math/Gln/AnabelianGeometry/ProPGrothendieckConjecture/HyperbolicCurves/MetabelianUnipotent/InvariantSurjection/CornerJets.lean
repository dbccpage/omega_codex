import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.IsolatedRows
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.KernelTrace.KoszulCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.ExponentialGerms.FieldContinuity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Intertwining.FormalCocycles

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]
theorem o1_key {K i : ℕ} (h : i ≤ K) (e f : ℂ_[p]⟦X⟧) : coeff i (e * f) = ∑ j : Fin (K + 1), coeff i (e * X ^ (j : ℕ)) * coeff j f := by
  rw [Fin.sum_univ_eq_sum_range (fun j => coeff i (e * X ^ j) * coeff j f), mul_comm e, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (Finset.sum_congr rfl fun j m => ?_).trans (Finset.sum_subset (Finset.range_subset_range.2 (Nat.succ_le_succ h)) fun j _ m => ?_)
  · rw [coeff_mul_X_pow', if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 m)), mul_comm]
  · rw [coeff_mul_X_pow', if_neg fun o => m (Finset.mem_range.2 (Nat.lt_succ_iff.2 o)), zero_mul]
theorem o1_mul {L K n : ℕ} (r : L ≤ K) (e c f g : ℂ_[p]⟦X⟧) : affineMultiplicationMatrix L 0 (K + 1) e c * affineMultiplicationMatrix K 0 n f g = affineMultiplicationMatrix L 0 n (e * f) (c + e * g) := by
  ext i j
  have u : ∀ m : Fin (K + 1), (m : ℕ) ≤ K := fun m => Nat.lt_succ_iff.1 m.2
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [affineMultiplicationMatrix, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, Fin.is_lt, u, if_true, lt_irrefl, if_false, Nat.not_succ_le_self, series_rd_at_zero_eq_coeff (u _)]
  by_cases a : (i : ℕ) ≤ L <;> by_cases b : (j : ℕ) < n <;> simp only [a, b, if_true, if_false]
  · simp only [series_rd_at_zero_eq_coeff a]
    rw [mul_assoc, o1_key (a.trans r) e (f * _), mul_zero, add_zero]
  · simp only [series_rd_at_zero_eq_coeff a]
    rw [map_add, o1_key (a.trans r) e g, mul_one, add_comm]
  · simp
  · simp
theorem o1_add (K n : ℕ) (e c d : ℂ_[p]⟦X⟧) : affineMultiplicationMatrix K 0 n e (c + d) = affineMultiplicationMatrix K 0 n e c + (affineMultiplicationMatrix K 0 n 0 d - affineMultiplicationMatrix K 0 n 0 0) := by
  ext i j
  simp only [affineMultiplicationMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply]
  split_ifs with a <;> simp [series_rd_at_zero_eq_coeff, *]
variable {Y : ClosedProPSurfaceGroup p} {Z : ClosedCurveField p} (A : Cu Z Y.Q) (V : A.P) {μ : Y.Q → ℂ_[p]} {c d : Y.Q → ℂ_[p]⟦X⟧}
theorem o1_baer {n : ℕ} {ρ σ τ N : Y.Q → Matrix (Fin n) (Fin n) ℂ_[p]} {π : Matrix (Fin n) (Fin n) ℂ_[p]} (a : isContinuousMatrixRep ρ) (b : isContinuousMatrixRep σ) (c : isContinuousMatrixRep τ) (p2 : π * π = π)
    (h : ∀ u, τ u = ρ u + N u ∧ N u * π = N u ∧ π * σ u = π ∧ π * τ u = π ∧ σ u - π = ρ u - ρ u * π + N u ∧ ∀ v, N (u * v) = ρ u * N v + N u) :
    A.representationField τ V * π = A.representationField ρ V * π + (1 - π) * A.representationField σ V * π := by
  let E := finSumFinEquiv (m := n) (n := n)
  obtain rfl : N = fun u => τ u - ρ u := funext fun u => eq_sub_of_add_eq' (h u).1.symm
  have R : isContinuousMatrixRep fun u => (Matrix.fromBlocks (ρ u) (τ u - ρ u) 0 1).submatrix E.symm E.symm :=
    ⟨(a.1.matrix_fromBlocks (c.1.sub a.1) continuous_const continuous_const).matrix_submatrix _ _, by simp [a.2.1, c.2.1], fun u v => by
      beta_reduce
      rw [show τ (u * v) - ρ (u * v) = _ from (h u).2.2.2.2.2 v]
      simp [Matrix.fromBlocks_multiply, a.2.2]⟩
  obtain ⟨T, T', k⟩ : ∃ T T', ∀ {κ} (P P' : Matrix (Fin n) (Fin n) ℂ_[p]), isContinuousMatrixRep κ → (∀ u, P * κ u = ρ u * P + (τ u - ρ u) * P' ∧ P' * κ u = P') → P * A.representationField κ V = T * P + T' * P' := by
    let W := A.representationField (fun u => (Matrix.fromBlocks (ρ u) (τ u - ρ u) 0 1).submatrix E.symm E.symm) V
    refine ⟨W.submatrix (E ∘ .inl) (E ∘ .inl), W.submatrix (E ∘ .inl) (E ∘ .inr), fun {κ} P P' r e => Matrix.ext fun i j => ?_⟩
    have := congrFun (congrFun (representationField_intertwine A Y.odd V r R ((Matrix.fromRows P P').submatrix E.symm id) fun u => by
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_mul_fromRows, ← Matrix.submatrix_id_id (κ u), ← Equiv.coe_refl, Matrix.submatrix_mul_equiv, Matrix.fromRows_mul]
      simp [e]) (E (.inl i))) j
    simp only [Matrix.mul_apply, ← E.sum_comp, Fintype.sum_sum_type, Matrix.submatrix_apply, E.symm_apply_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, id] at this
    exact this
  have k1 := k 1 0 a fun u => by simp
  have k2 := k (1 - π) π b fun u => ⟨by rw [sub_mul, one_mul, (h u).2.2.1, (h u).2.2.2.2.1, (h u).2.1, mul_sub, mul_one], (h u).2.2.1⟩
  have k3 := k 1 π c fun u => ⟨by rw [(h u).2.1]; simp, (h u).2.2.2.1⟩
  rw [one_mul] at k1 k3
  rw [k1, k2, k3]
  simp [add_mul, mul_assoc, sub_mul, p2]
variable (μ c) in
def cornerJetSeries₂ : ℂ_[p]⟦X⟧ := mk fun K => daT (fun a => ex (μ a)) c A V K 0 (Fin.last K)
section
variable (hm : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 μ) (o : c ∈ formalCocycleModule μ)
include hm o
omit A V in
theorem o1_R (K : ℕ) : isContinuousMatrixRep fun a => affineMultiplicationMatrix K 0 (K + 1) (ex (μ a)) (c a) := by
  have e1 : ex (μ 1) = 1 := by rw [twistedCocycle_one_eq_zero hm, expSeries_zero₃]
  have := (cocycle_continuous_and_map_mul hm).2.1
  refine ⟨continuous_pi fun i => continuous_pi fun j => ?_, by simp only [e1, show c 1 = 0 by simpa [e1] using o.2 1 1, affineMultiplicationMatrix_one], fun u v => by simp only [o1_mul le_rfl, map_mul_of_trivial_cocycle hm, expSeries_add₂, o.2]⟩
  simp only [affineMultiplicationMatrix, Matrix.of_apply]
  split_ifs with a
  · simp only [series_rd_at_zero_eq_coeff a, coeff_mul_X_pow', coeff_expSeries₂]
    split_ifs <;> fun_prop
  · simpa only [series_rd_at_zero_eq_coeff a] using o.1 _
  all_goals exact continuous_const
theorem o1_nat (β : ℂ_[p]⟦X⟧) {L K : ℕ} (r : L ≤ K) : coeff L (cornerJetSeries₂ A V μ (β • c)) = ∑ j : Fin (K + 1), coeff L (β * X ^ (j : ℕ)) * daT (fun a => ex (μ a)) c A V K 0 j := by
  have := congrFun (congrFun (representationField_intertwine A Y.odd V (o1_R hm o K) (o1_R hm ((formalCocycleModule μ).smul_mem β o) L) (affineMultiplicationMatrix L 0 (K + 1) β 0) fun u => by
    rw [o1_mul r, o1_mul le_rfl]; simp [mul_comm]) (Fin.last L).castSucc) (Fin.last _)
  have u : ∀ m : Fin (L + 1), (m : ℕ) ≤ L := fun m => Nat.lt_succ_iff.1 m.2
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := L + 1)] at this
  simp only [affineMultiplicationMatrix.eq_1 L 0 (K + 1) β, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, Fin.is_lt, u, if_true, lt_irrefl, if_false, Nat.not_succ_le_self, le_refl, series_rd_zero, mul_one,
    zero_mul, mul_zero, add_zero, zero_add, Finset.sum_const_zero, series_rd_at_zero_eq_coeff le_rfl, map_zero] at this
  rw [cornerJetSeries₂, coeff_mk]
  exact this.symm
theorem o1_smul (β : ℂ_[p]⟦X⟧) : cornerJetSeries₂ A V μ (β • c) = β * cornerJetSeries₂ A V μ c := PowerSeries.ext fun K => by
  rw [o1_nat A V hm o β le_rfl, o1_key le_rfl β (cornerJetSeries₂ A V μ c)]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have := o1_nat A V hm o 1 (Nat.lt_succ_iff.1 j.2)
  rw [one_smul] at this
  simp [this, coeff_X_pow, Fin.val_inj]
theorem o1_sum (o' : d ∈ formalCocycleModule μ) : cornerJetSeries₂ A V μ (c + d) = cornerJetSeries₂ A V μ c + cornerJetSeries₂ A V μ d := PowerSeries.ext fun K => by
  have z := fun e c => o1_add (p := p) K (K + 1) e 0 c
  simp only [zero_add] at z
  have := congrFun (congrFun (o1_baer A V (o1_R hm o K) (o1_R hm o' K) (o1_R hm (add_mem o o') K) (π := affineMultiplicationMatrix K 0 (K + 1) 0 0) (N := fun u => affineMultiplicationMatrix K 0 (K + 1) 0 (d u) - affineMultiplicationMatrix K 0 (K + 1) 0 0)
    (by simp [o1_mul]) fun u => ⟨o1_add _ _ _ _ _, by simp [o1_mul, sub_mul], by simp [o1_mul], by simp [o1_mul], by
      rw [o1_mul le_rfl, z (ex _) (d u), z (ex _) (c u)]; simp only [mul_zero, add_zero]; abel, fun v => by
      simp only [o'.2, mul_sub, o1_mul le_rfl, mul_zero, add_zero]; rw [o1_add, o1_add]; abel⟩) (Fin.last K).castSucc) (Fin.last _)
  have u : ∀ m : Fin (K + 1), (m : ℕ) ≤ K := fun m => Nat.lt_succ_iff.1 m.2
  have q : ∀ (T : Matrix (Fin (K + 2)) (Fin (K + 2)) ℂ_[p]) i, (T * affineMultiplicationMatrix K (0 : ℂ_[p]) (K + 1) 0 0 : Matrix _ _ _) i (Fin.last _) = T i (Fin.last _) := fun T i => by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp [affineMultiplicationMatrix, u, series_rd_zero]
  rw [Matrix.add_apply, q, q, q, sub_mul, one_mul, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left (by simp [affineMultiplicationMatrix, series_rd_zero]) _, sub_zero] at this
  simp only [map_add, cornerJetSeries₂, coeff_mk]
  exact this
end
theorem cornerJetSeries_eq_of_bounded_family₂ (nm : ∀ a, ‖μ a‖ * p ≤ ((p : ℝ) ^ 12)⁻¹) (F : isCocycleFamilyOnUnitDisc (fun a => ex (μ a)) c) (cb : ∀ a, Bd 1 1 (c a)) {g : ℂ_[p]⟦X⟧} {N : ℝ} (gb : Bd 1 N g)
    (H : ∀ y : ℂ_[p], ‖y‖ < 1 → A.bz (fun a => exp (y * μ a)) (fun a => sv (c a) y) V = sv g y) : cornerJetSeries₂ A V μ c = g := by
  have p1 := rw_p1 (p := p)
  obtain ⟨b, b0, hb⟩ := NormedField.exists_norm_lt ℂ_[p] (r := ((p : ℝ) ^ 12)⁻¹) (by positivity)
  obtain ⟨M, hM⟩ := field_bounded_of_small_rep Y.odd mo_holds₂ (circle_charts_with_derivation_of_base padicSimpson_w0) padicSimpson_areEdgeRepresentatives hu_holds sg_holds₂ (co_rc0 A.mp ⊤) (fun s hs => A.mp.ft hs.1) V.2
  have F' := isCocycleFamilyOnUnitDisc_smul F b
  set θ := daT (fun a => ex (μ a)) c A V
  have tb : ∀ K z, ‖z‖ < 1 → ‖θ K z (Fin.last K)‖ ≤ ‖b⁻¹‖ * M := fun K z hz => by
    have k := jetField_smul_eq_sum A F' V b⁻¹ hz hz (K := K) (.inl ⟨le_rfl, rfl⟩)
    simp only [inv_smul_smul₀ (norm_pos_iff.1 b0)] at k
    rw [Finset.sum_eq_single (Fin.last K) (fun j _ n => by rw [series_rd_X_pow le_rfl (Nat.lt_succ_iff.1 j.2), if_neg fun e => n (Fin.ext e.symm), zero_mul]) (by simp), Fin.val_last, series_rd_X_pow le_rfl le_rfl,
      if_pos rfl, one_mul] at k
    rw [show θ K z (Fin.last K) = _ from k, norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _ _ (jetRepresentation_continuous_on_unitDisc A F' hz K ⊤) (fun u _ => am_norm (coeff_bound_exp_sub_one (nm _) ((nm _).trans (inv_le_one_of_one_le₀ (one_le_pow₀ p1.le))))
      (series_bounded_mono (series_bounded_smul b (cb _)) zero_le_one le_rfl (by linarith)) hz) _ _) (norm_nonneg _)
  have z0 : ‖(0 : ℂ_[p])‖ < 1 := by simp
  have nat := fun K L z w hz hw r => jetField_smul_eq_sum A F V 1 (K := K) (L := L) (z := z) (w := w) hz hw r
  simp only [one_smul, one_mul] at nat
  replace nat : ∀ K L (z w : ℂ_[p]), ‖z‖ < 1 → ‖w‖ < 1 → (L ≤ K ∧ w = z ∨ L < K ∧ w = 0) → θ L w (Fin.last L) = ∑ j : Fin (K + 1), truncatedSeriesCoordinate L w L (X ^ (j : ℕ)) * θ K z j := nat
  have eb : Bd 1 (‖b⁻¹‖ * M) (cornerJetSeries₂ A V μ c) := fun k => by rw [cornerJetSeries₂, coeff_mk, one_pow, mul_one]; exact tb k 0 z0
  refine mp_ident eb gb one_pos one_pos fun z hz => ?_
  have e2 : ∀ K, ∑ j ∈ Finset.range K, θ j 0 (Fin.last j) * z ^ j = θ 0 z (Fin.last 0) - z ^ K * θ K z (Fin.last K) := fun K => by
    rw [nat K 0 z z hz hz (.inl ⟨K.zero_le, rfl⟩), Fin.sum_univ_castSucc, series_rd_order_zero_eq_seriesValue, seriesValue_X_pow, Fin.val_last, add_sub_cancel_right, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [nat K j z 0 hz z0 (.inr ⟨j.2, rfl⟩), series_rd_order_zero_eq_seriesValue, seriesValue_X_pow, Finset.sum_eq_single j.castSucc (fun m _ h => by
      rw [series_rd_at_zero_eq_coeff le_rfl, coeff_X_pow, if_neg fun e => h (Fin.ext e.symm), zero_mul]) (by simp), series_rd_at_zero_eq_coeff le_rfl]
    simp [mul_comm]
  have e3 : Tendsto (fun K => z ^ K * θ K z (Fin.last K)) atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun K => ‖z‖ ^ K * (‖b⁻¹‖ * M)) (fun K => ?_) (by simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz).mul_const _)
    rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (tb K z hz) (by positivity)
  have e1 := jetField_zero_eq_form A (e := fun a => ex (μ a)) (c := c) V z
  simp only [mp_ex] at e1
  rw [← H z hz, ← e1]
  refine tendsto_nhds_unique (summable_norm_coeff_mul_pow₃ eb hz).of_norm.hasSum.tendsto_sum_nat ?_
  simp only [cornerJetSeries₂, coeff_mk]
  exact (by simpa only [sub_zero] using e3.const_sub (θ 0 z (Fin.last 0)) : Tendsto _ _ _).congr fun K => (e2 K).symm
theorem o1_holds : O1 := by
  rintro p _ Y S O h x hx ch Z A - - rfl r i e l V g d a v hl b0 rw ⟨fd, -, b, hb⟩
  have p1 := rw_p1 (p := p)
  have p0 := zero_lt_one.trans p1
  have q1 : ((p : ℝ) ^ 12)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ p1.le)
  obtain ⟨w, w0, hw⟩ := NormedField.exists_norm_lt ℂ_[p] (r := ((p : ℝ) ^ 12)⁻¹ / p) (by positivity)
  replace w0 := norm_pos_iff.1 w0
  have w1 : ‖w‖ < (p : ℝ)⁻¹ := hw.trans_le (by rw [← one_div (p : ℝ)]; gcongr)
  obtain ⟨μ, eμ⟩ : ∃ μ : Y.Q → ℂ_[p], ∀ u, μ u = l u * w := ⟨_, fun _ => rfl⟩
  have hm : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 μ := by convert twistedCocycle_smul_add hl.1 (twistedCocycle_zero hl.1) w using 1; funext u; simp [eμ, mul_comm]
  have nm : ∀ u, ‖μ u‖ * p ≤ ((p : ℝ) ^ 12)⁻¹ := fun u => (le_div_iff₀ p0).1 (by rw [eμ, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hl.2 u trivial)).trans hw.le)
  have re : ∀ u, rescale w (ex (l u)) = ex (μ u) := fun u => by rw [ex, rescale_rescale, eμ, ex]
  let ζ : CharacterSpace₂ p (⊤ : Subgroup Y.Q) := ⟨1, dp_z0 hl.1, fun u o => (o trivial).elim⟩
  have pt : ∀ y : ℂ_[p], ‖y‖ < 1 → ‖w * y‖ < (p : ℝ)⁻¹ ∧ ∃ ψ : CharacterSpace₂ p ⊤, (∀ u ∈ (⊤ : Subgroup Y.Q), ψ.1 u = ζ.1 u * exp (w * y * l u)) ∧ (fun u => exp (y * μ u)) = ψ.1 := fun y o => by
    have : ‖w * y‖ < (p : ℝ)⁻¹ := ((norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) o.le)).trans_lt w1
    exact ⟨this, (k2_pt Y.odd hl ζ this).imp fun ψ k => ⟨k, funext fun u => ((k u trivial).trans ((one_mul _).trans (congrArg exp (by rw [eμ]; ring)))).symm⟩⟩
  choose c F cb c1 cv using fun j => exists_koszul_cocycle_family characterDiscOfFreeGroup_holds S hx ch i j hm (fun u => (nm u).trans q1) ζ
  simp only [ζ, Pi.one_apply, one_smul, one_mul] at F cv
  have be : ∀ u, Bd 1 1 (ex (μ u)) := fun u => series_bounded_expSeries Fact.out mp_norm_p zero_le_one (by simpa using (nm u).trans q1)
  have bd : ∀ u, Bd 1 1 (ex (μ u) - 1) := fun u => series_bounded_sub zero_le_one (be u) series_bounded_one
  have sb : ∀ u y, ‖y‖ < 1 → sv (ex (μ u) - 1) y = exp (y * μ u) - 1 := fun u y o => by rw [seriesValue_sub le_rfl (overconvergent_of_bound (be _) o) overconvergent_one, mp_one, mp_ex]
  have cz : ∀ j, c j ∈ formalCocycleModule μ := fun j => ⟨(F j).2.1.1, fun u v => ((F j).2.2.2.2 u v).2⟩
  have cx : ∀ j k, c j (x k) = rescale w (kv i j (ex ∘ l ∘ x - 1) k) := fun j k => by
    rw [show rescale w _ = (standardSymplecticMatrix₃ j k : ℂ_[p]) • (ex (μ (x i)) - 1) - (standardSymplecticMatrix₃ i k : ℂ_[p]) • (ex (μ (x j)) - 1) by
      simp only [(kv_eq_jv_smul_sub_and_norm_le_one i j k _).1, map_sub, ← re]; congr 1 <;> ext n <;> simp [coeff_rescale, coeff_one] <;> split_ifs <;> simp [*, mul_left_comm]]
    refine mp_ident (cb j _) (series_bounded_sub zero_le_one (bd_smul_le (kv_eq_jv_smul_sub_and_norm_le_one i j k 0).2 (bd _)) (bd_smul_le (kv_eq_jv_smul_sub_and_norm_le_one i i k 0).2 (bd _))) one_pos one_pos fun y o => ?_
    obtain ⟨-, ψ, -, t⟩ := pt y o
    rw [seriesValue_sub le_rfl (boundedBeyondRadius_smul _ (overconvergent_of_bound (bd _) o)) (boundedBeyondRadius_smul _ (overconvergent_of_bound (bd _) o)), mp_smul, mp_smul, sb _ _ o, sb _ _ o, show sv (c j (x k)) y = _ from congrFun (cv j y o) (x k),
      show kc _ x i _ j (x k) = _ from congrFun (kc_cocycle_and_comp_eq_kv characterDiscOfFreeGroup_holds S hx ch (t ▸ ψ.2.1) i j).2 k]
    simp [kv, mul_comm]
  have t1 : ∀ k, cornerJetSeries₂ A V μ (c (e k)) = rescale w (g k) := fun k => by
    obtain ⟨⟨M, m⟩, s⟩ := rw ζ k rfl
    refine cornerJetSeries_eq_of_bounded_family₂ A V nm (F _) (cb _) (N := M) (fun n => le_trans (by rw [coeff_rescale, norm_mul, norm_pow, one_pow, mul_one, mul_comm]; gcongr) (m n)) fun y o => ?_
    obtain ⟨o', ψ, s', t⟩ := pt y o
    rw [cv _ y o, t, mp_rescale, ← s _ ψ o' s']
  have t2 : cornerJetSeries₂ A V μ (ex ∘ μ - 1) = 0 := cornerJetSeries_eq_of_bounded_family₂ A V nm ⟨(F i).1, ⟨(exp_sub_one_mem_formalCocycleModule hm).1, 1, bd⟩, (F i).2.2.1, sub_eq_zero.2 (F i).2.2.1, fun u v => ⟨((F i).2.2.2.2 u v).1, (exp_sub_one_mem_formalCocycleModule hm).2 u v⟩⟩ bd (series_bounded_zero le_rfl) fun y o => by
    obtain ⟨o', ψ, s', t⟩ := pt y o
    rw [show (fun u => sv ((ex ∘ μ - 1) u) y) = ψ.1 - 1 from t ▸ funext fun u => sb u y o, t, ((koszulCocycleRows_holds p Y S ⊤ h x hx ch Z A i i).2.2.2 l hl).1 _ _ _ (isExponentialOnLine_and_eq_one Y.odd hl ζ o' (fun u _ => one_pow (p ^ 0)) ψ s').1,
      Pi.smul_apply, b0, smul_zero, mp_zero]
  have dz : rescale w ∘ d ∈ formalCocycleModule μ := ⟨fun k => by simp only [Function.comp, coeff_rescale]; exact continuous_const.mul (fd.1 k), fun u v => by simp only [Function.comp, fd.2, map_add, map_mul, re]⟩
  let T : formalCocycleModule μ →ₗ[ℂ_[p]⟦X⟧] ℂ_[p]⟦X⟧ := ⟨⟨fun f => cornerJetSeries₂ A V μ f, fun f f' => o1_sum A V hm f.2 f'.2⟩, fun β f => o1_smul A V hm f.2 β⟩
  have U : ∀ f : formalCocycleModule μ, (∀ k, f.1 (x k) = 0) → f = 0 := fun f z => by
    have : ∀ n u, coeff n (f.1 u) = 0 := fun n => n.strong_induction_on fun n k u => twisted_cocycle_eqOn_of_comp_eq hx (cocycle_lowest_coeff_of_mem_formalCocycleModule f.2 n k) (dp_z0 hm) (funext fun j => by simp [z]) trivial
    exact Subtype.ext (funext fun u => PowerSeries.ext fun n => this n u)
  have k := congrArg T (sub_eq_zero.1 (U (rescale w a • ⟨_, dz⟩ - (∑ k, rescale w (v k) • ⟨_, cz (e k)⟩ + rescale w b • ⟨_, exp_sub_one_mem_formalCocycleModule hm⟩)) fun k => by
    simpa [cx, re, sub_eq_zero] using congrArg (rescale w) (congrFun hb k)))
  simp only [map_add, map_sum, map_smul, smul_eq_mul] at k
  replace k : rescale w a * cornerJetSeries₂ A V μ (rescale w ∘ d) = ∑ k, rescale w (v k) * cornerJetSeries₂ A V μ (c (e k)) + rescale w b * cornerJetSeries₂ A V μ (ex ∘ μ - 1) := k
  refine ⟨rescale w⁻¹ (cornerJetSeries₂ A V μ (rescale w ∘ d)), ?_, ?_, ?_⟩
  · simpa [t1, t2, rescale_rescale, w0, dotProduct, mul_comm] using congrArg (rescale w⁻¹) k.symm
  · rw [coeff_rescale, cornerJetSeries₂, coeff_mk, jetField_zero_eq_form]
    simp only [mp_ex, zero_mul, exp_zero, pow_zero, one_mul]
    simp only [mp_at_zero, Function.comp, coeff_rescale, pow_zero, one_mul]
    rfl
  · have D : IsFirstOrderDeformation₂ 1 l (fun y => coeff 0 (d y)) fun y => coeff 1 (d y) := ⟨cocycle_lowest_coeff_of_mem_formalCocycleModule fd 0 fun _ o => (Nat.not_lt_zero _ o).elim, hl.1, fd.1 1, fun u v => by
      simp [fd.2, coeff_mul, Finset.Nat.antidiagonal_succ, coeff_expSeries₂, -coeff_zero_eq_constantCoeff]; ring⟩
    have := congrFun (congrFun (representationField_intertwine A Y.odd V (o1_R hm dz 1) (isRep_upperTriangular_three D) !![0, w⁻¹, 0; 1, 0, 0; 0, 0, 1] fun u => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, affineMultiplicationMatrix, series_rd_at_zero_eq_coeff, coeff_expSeries₂, coeff_succ_mul_X, coeff_zero_mul_X, coeff_rescale, eμ, -coeff_zero_eq_constantCoeff] <;> field_simp) 0) 2
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Cu.co, daT, cornerJetSeries₂, coeff_rescale, Cu.representationField] using this
end ProPGrothendieck.HyperbolicCurves
