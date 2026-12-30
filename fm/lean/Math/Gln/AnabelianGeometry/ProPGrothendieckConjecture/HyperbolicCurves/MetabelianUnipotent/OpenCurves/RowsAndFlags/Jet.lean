import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.RowsAndFlags.Flag
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.CornerJets

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix
section
variable {p : ℕ} [Fact p.Prime] {Y : rfG p} {e c : Y.Q → ℂ_[p]⟦X⟧}
variable (c) in
def isBoundedContinuousFamily : Prop := (∀ k, Continuous fun a => coeff k (c a)) ∧ ∃ K, ∀ a, Bd 1 K (c a)
variable (e c) in
def isCocycleFamilyUnitDisc : Prop := isBoundedContinuousFamily e ∧ isBoundedContinuousFamily c ∧ e 1 = 1 ∧ c 1 = 0 ∧ ∀ a b, e (a * b) = e a * e b ∧ c (a * b) = c a + e a * c b
theorem continuous_an_rd_of_isBoundedContinuousFamily (H : isBoundedContinuousFamily c) {y : ℂ_[p]} (hy : ‖y‖ < 1) (K i : ℕ) : Continuous fun a => truncatedSeriesCoordinate K y i (c a) := by
  obtain ⟨a, M, b⟩ := H
  unfold truncatedSeriesCoordinate; split_ifs
  · exact a i
  · exact continuousOn_univ.1 (continuousOn_seriesValue_of_bounded (c := fun a => powerSeriesTail K (c a)) (fun k => by simpa [powerSeriesTail] using a (k + K)) (fun a _ => bd_seriesTail (b a) K) hy)
theorem isCocycleFamilyUnitDisc_smul (H : isCocycleFamilyUnitDisc e c) (β : ℂ_[p]) : isCocycleFamilyUnitDisc e fun a => β • c a := ⟨H.1, ⟨fun k => (H.2.1.1 k).const_smul β, _, fun a => series_bounded_smul β (H.2.1.2.choose_spec a)⟩, H.2.2.1,
  by simp [H.2.2.2.1], fun a b => ⟨(H.2.2.2.2 a b).1, by simp [H.2.2.2.2]⟩⟩
variable {Z : ClosedCurveField p} (A : Cu Z Y.Q)
theorem cocycleFamily_rc (H : isCocycleFamilyUnitDisc e c) {y : ℂ_[p]} (hy : ‖y‖ < 1) (K : ℕ) (N : OpenSubgroup Y.Q) : IsUnramifiedContinuousRep Z A.t A.B (co_sub A.mp N.toSubgroup) fun s => affineMultiplicationMatrix K y (K + 1) (e (A.π s)) (c (A.π s)) := by
  obtain ⟨⟨a, _, b⟩, ⟨a', _, b'⟩, e1, c1, m⟩ := id H
  refine co_rc A.mp N (ρ := fun a => affineMultiplicationMatrix K y (K + 1) (e a) (c a)) (continuous_pi fun i => continuous_pi fun j => ?_).continuousOn (by simp only [e1, c1, affineMultiplicationMatrix_one]) fun u _ v _ => by
    simp only [affineMultiplicationMatrix_mul (b u) (b' u) (b v) (b' v) hy (.inl ⟨le_rfl, rfl⟩), m]
  simp only [affineMultiplicationMatrix, Matrix.of_apply]
  split_ifs
  · refine continuous_an_rd_of_isBoundedContinuousFamily ⟨fun k => ?_, _, fun u => series_bounded_mul zero_le_one (b u) (coeff_bound_X_pow _)⟩ hy _ _
    simp only [coeff_mul_X_pow']
    split_ifs
    exacts [a _, continuous_const]
  exacts [continuous_an_rd_of_isBoundedContinuousFamily H.2.1 hy _ _, continuous_const, continuous_const]
variable (e c) in
def cocycleFamilyJet (V : A.P) (K : ℕ) (y : ℂ_[p]) (i : Fin (K + 1)) : ℂ_[p] := th Z A.t (fun s => affineMultiplicationMatrix K y (K + 1) (e (A.π s)) (c (A.π s))) V i.castSucc (Fin.last _)
theorem cocycleFamilyJet_smul_last (H : isCocycleFamilyUnitDisc e c) (V : A.P) (β : ℂ_[p]) {K L : ℕ} {z w : ℂ_[p]} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (r : L ≤ K ∧ w = z ∨ L < K ∧ w = 0) :
    cocycleFamilyJet e (fun a => β • c a) A V L w (Fin.last L) = β * ∑ j : Fin (K + 1), truncatedSeriesCoordinate L w L (X ^ (j : ℕ)) * cocycleFamilyJet e c A V K z j := by
  obtain ⟨⟨-, _, b⟩, ⟨-, _, b'⟩, -⟩ := id H
  have o : Bd 1 _ (β • 1 : ℂ_[p]⟦X⟧) := series_bounded_smul β series_bounded_one
  have := congrFun (congrFun ((fieldNaturality_holds p Z Y.odd _ _ _ _ _ (cocycleFamily_rc A H hz K ⊤) V V.2).1 _ _ _ (affineMultiplicationMatrix L w (K + 1) (β • 1) 0) (cocycleFamily_rc A (isCocycleFamilyUnitDisc_smul H β) hw L ⊤) (gm_of_forall fun s => by
    rw [affineMultiplicationMatrix_mul o (series_bounded_zero le_rfl) (b _) (b' _) hw r, affineMultiplicationMatrix_mul (b _) (series_bounded_smul β (b' _)) o (series_bounded_zero le_rfl) hw (.inl ⟨le_rfl, rfl⟩)]
    simp)) (Fin.last L).castSucc) (Fin.last _)
  have u : ∀ m : Fin (L + 1), (m : ℕ) ≤ L := fun m => Nat.lt_succ_iff.1 m.2
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := L + 1)] at this
  simpa only [cocycleFamilyJet, affineMultiplicationMatrix, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, Fin.is_lt, u, if_true, lt_irrefl, if_false, Nat.not_succ_le_self, le_refl, series_rd_zero, one_mul, mul_one,
    zero_mul, mul_zero, add_zero, zero_add, Finset.sum_const_zero, smul_mul_assoc, series_rd_smul, Finset.mul_sum, mul_assoc] using this.symm
theorem cocycleFamilyJet_zero (V : A.P) (y : ℂ_[p]) : cocycleFamilyJet e c A V 0 y (Fin.last 0) = A.bz (fun a => sv (e a) y) (fun a => sv (c a) y) V := by
  have : (fun s => affineMultiplicationMatrix 0 y 1 (e (A.π s)) (c (A.π s))) = fun s => !![sv (e (A.π s)) y, sv (c (A.π s)) y; 0, 1] := by
    funext s; ext i j
    fin_cases i <;> fin_cases j <;> simp [affineMultiplicationMatrix, series_rd_order_zero_eq_seriesValue] <;> rfl
  rw [cocycleFamilyJet, this]; rfl
end
variable {p : ℕ} [Fact p.Prime]
variable {Y : rfG p} {Z : ClosedCurveField p} (A : Cu Z Y.Q) (V : A.P) {μ : Y.Q → ℂ_[p]} {c d : Y.Q → ℂ_[p]⟦X⟧}
theorem representationField_baer_sum {n : ℕ} {ρ σ τ N : Y.Q → Matrix (Fin n) (Fin n) ℂ_[p]} {π : Matrix (Fin n) (Fin n) ℂ_[p]} (a : isContinuousMatrixRep ρ) (b : isContinuousMatrixRep σ) (c : isContinuousMatrixRep τ) (p2 : π * π = π)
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
def cornerJetSeries : ℂ_[p]⟦X⟧ := mk fun K => cocycleFamilyJet (fun a => ex (μ a)) c A V K 0 (Fin.last K)
section
variable (hm : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 μ) (o : c ∈ formalCocycleModule μ)
include hm o
omit A V in
theorem isRep_jet_matrix (K : ℕ) : isContinuousMatrixRep fun a => affineMultiplicationMatrix K 0 (K + 1) (ex (μ a)) (c a) := by
  have e1 : ex (μ 1) = 1 := by rw [twistedCocycle_one_eq_zero hm, expSeries_zero₃]
  have := (cocycle_continuous_and_map_mul hm).2.1
  refine ⟨continuous_pi fun i => continuous_pi fun j => ?_, by simp only [e1, show c 1 = 0 by simpa [e1] using o.2 1 1, affineMultiplicationMatrix_one], fun u v => by simp only [o1_mul le_rfl, map_mul_of_trivial_cocycle hm, expSeries_add₂, o.2]⟩
  simp only [affineMultiplicationMatrix, Matrix.of_apply]
  split_ifs with a
  · simp only [series_rd_at_zero_eq_coeff a, coeff_mul_X_pow', coeff_expSeries₂]
    split_ifs <;> fun_prop
  · simpa only [series_rd_at_zero_eq_coeff a] using o.1 _
  all_goals exact continuous_const
theorem coeff_cornerJetSeries_smul (β : ℂ_[p]⟦X⟧) {L K : ℕ} (r : L ≤ K) : coeff L (cornerJetSeries A V μ (β • c)) = ∑ j : Fin (K + 1), coeff L (β * X ^ (j : ℕ)) * cocycleFamilyJet (fun a => ex (μ a)) c A V K 0 j := by
  have := congrFun (congrFun (representationField_intertwine A Y.odd V (isRep_jet_matrix hm o K) (isRep_jet_matrix hm ((formalCocycleModule μ).smul_mem β o) L) (affineMultiplicationMatrix L 0 (K + 1) β 0) fun u => by
    rw [o1_mul r, o1_mul le_rfl]; simp [mul_comm]) (Fin.last L).castSucc) (Fin.last _)
  have u : ∀ m : Fin (L + 1), (m : ℕ) ≤ L := fun m => Nat.lt_succ_iff.1 m.2
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := L + 1)] at this
  simp only [affineMultiplicationMatrix.eq_1 L 0 (K + 1) β, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, Fin.is_lt, u, if_true, lt_irrefl, if_false, Nat.not_succ_le_self, le_refl, series_rd_zero, mul_one,
    zero_mul, mul_zero, add_zero, zero_add, Finset.sum_const_zero, series_rd_at_zero_eq_coeff le_rfl, map_zero] at this
  rw [cornerJetSeries, coeff_mk]
  exact this.symm
theorem cornerJetSeries_smul (β : ℂ_[p]⟦X⟧) : cornerJetSeries A V μ (β • c) = β * cornerJetSeries A V μ c := PowerSeries.ext fun K => by
  rw [coeff_cornerJetSeries_smul A V hm o β le_rfl, o1_key le_rfl β (cornerJetSeries A V μ c)]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have := coeff_cornerJetSeries_smul A V hm o 1 (Nat.lt_succ_iff.1 j.2)
  rw [one_smul] at this
  simp [this, coeff_X_pow, Fin.val_inj]
theorem cornerJetSeries_add (o' : d ∈ formalCocycleModule μ) : cornerJetSeries A V μ (c + d) = cornerJetSeries A V μ c + cornerJetSeries A V μ d := PowerSeries.ext fun K => by
  have z := fun e c => o1_add (p := p) K (K + 1) e 0 c
  simp only [zero_add] at z
  have := congrFun (congrFun (representationField_baer_sum A V (isRep_jet_matrix hm o K) (isRep_jet_matrix hm o' K) (isRep_jet_matrix hm (add_mem o o') K) (π := affineMultiplicationMatrix K 0 (K + 1) 0 0) (N := fun u => affineMultiplicationMatrix K 0 (K + 1) 0 (d u) - affineMultiplicationMatrix K 0 (K + 1) 0 0)
    (by simp [o1_mul]) fun u => ⟨o1_add _ _ _ _ _, by simp [o1_mul, sub_mul], by simp [o1_mul], by simp [o1_mul], by
      rw [o1_mul le_rfl, z (ex _) (d u), z (ex _) (c u)]; simp only [mul_zero, add_zero]; abel, fun v => by
      simp only [o'.2, mul_sub, o1_mul le_rfl, mul_zero, add_zero]; rw [o1_add, o1_add]; abel⟩) (Fin.last K).castSucc) (Fin.last _)
  have u : ∀ m : Fin (K + 1), (m : ℕ) ≤ K := fun m => Nat.lt_succ_iff.1 m.2
  have q : ∀ (T : Matrix (Fin (K + 2)) (Fin (K + 2)) ℂ_[p]) i, (T * affineMultiplicationMatrix K (0 : ℂ_[p]) (K + 1) 0 0 : Matrix _ _ _) i (Fin.last _) = T i (Fin.last _) := fun T i => by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp [affineMultiplicationMatrix, u, series_rd_zero]
  rw [Matrix.add_apply, q, q, q, sub_mul, one_mul, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left (by simp [affineMultiplicationMatrix, series_rd_zero]) _, sub_zero] at this
  simp only [map_add, cornerJetSeries, coeff_mk]
  exact this
end
theorem cornerJetSeries_eq_of_bounded_family (nm : ∀ a, ‖μ a‖ * p ≤ ((p : ℝ) ^ 12)⁻¹) (F : isCocycleFamilyUnitDisc (fun a => ex (μ a)) c) (cb : ∀ a, Bd 1 1 (c a)) {g : ℂ_[p]⟦X⟧} {N : ℝ} (gb : Bd 1 N g)
    (H : ∀ y : ℂ_[p], ‖y‖ < 1 → A.bz (fun a => exp (y * μ a)) (fun a => sv (c a) y) V = sv g y) : cornerJetSeries A V μ c = g := by
  have p1 := rw_p1 (p := p)
  obtain ⟨b, b0, hb⟩ := NormedField.exists_norm_lt ℂ_[p] (r := ((p : ℝ) ^ 12)⁻¹) (by positivity)
  obtain ⟨M, hM⟩ := field_bounded_of_small_rep Y.odd mo_holds₂ (circle_charts_with_derivation_of_base padicSimpson_w0) padicSimpson_areEdgeRepresentatives hu_holds sg_holds₂ (co_rc0 A.mp ⊤) (fun s hs => A.mp.ft hs.1) V.2
  have F' := isCocycleFamilyUnitDisc_smul F b
  set θ := cocycleFamilyJet (fun a => ex (μ a)) c A V
  have tb : ∀ K z, ‖z‖ < 1 → ‖θ K z (Fin.last K)‖ ≤ ‖b⁻¹‖ * M := fun K z hz => by
    have k := cocycleFamilyJet_smul_last A F' V b⁻¹ hz hz (K := K) (.inl ⟨le_rfl, rfl⟩)
    simp only [inv_smul_smul₀ (norm_pos_iff.1 b0)] at k
    rw [Finset.sum_eq_single (Fin.last K) (fun j _ n => by rw [series_rd_X_pow le_rfl (Nat.lt_succ_iff.1 j.2), if_neg fun e => n (Fin.ext e.symm), zero_mul]) (by simp), Fin.val_last, series_rd_X_pow le_rfl le_rfl,
      if_pos rfl, one_mul] at k
    rw [show θ K z (Fin.last K) = _ from k, norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _ _ (cocycleFamily_rc A F' hz K ⊤) (fun u _ => am_norm (coeff_bound_exp_sub_one (nm _) ((nm _).trans (inv_le_one_of_one_le₀ (one_le_pow₀ p1.le))))
      (series_bounded_mono (series_bounded_smul b (cb _)) zero_le_one le_rfl (by linarith)) hz) _ _) (norm_nonneg _)
  have z0 : ‖(0 : ℂ_[p])‖ < 1 := by simp
  have nat := fun K L z w hz hw r => cocycleFamilyJet_smul_last A F V 1 (K := K) (L := L) (z := z) (w := w) hz hw r
  simp only [one_smul, one_mul] at nat
  replace nat : ∀ K L (z w : ℂ_[p]), ‖z‖ < 1 → ‖w‖ < 1 → (L ≤ K ∧ w = z ∨ L < K ∧ w = 0) → θ L w (Fin.last L) = ∑ j : Fin (K + 1), truncatedSeriesCoordinate L w L (X ^ (j : ℕ)) * θ K z j := nat
  have eb : Bd 1 (‖b⁻¹‖ * M) (cornerJetSeries A V μ c) := fun k => by rw [cornerJetSeries, coeff_mk, one_pow, mul_one]; exact tb k 0 z0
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
  have e1 := cocycleFamilyJet_zero A (e := fun a => ex (μ a)) (c := c) V z
  simp only [mp_ex] at e1
  rw [← H z hz, ← e1]
  refine tendsto_nhds_unique (summable_norm_coeff_mul_pow₃ eb hz).of_norm.hasSum.tendsto_sum_nat ?_
  simp only [cornerJetSeries, coeff_mk]
  exact (by simpa only [sub_zero] using e3.const_sub (θ 0 z (Fin.last 0)) : Tendsto _ _ _).congr fun K => (e2 K).symm
variable {l : Y.Q → ℂ_[p]}
omit A V in
theorem first_order_cocycle_of_isFormalCocycle (hl : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (fd : IsFormalCocycle l d) : IsFirstOrderDeformation₂ 1 l (fun y => coeff 0 (d y)) fun y => coeff 1 (d y) := ⟨cocycle_lowest_coeff_of_mem_formalCocycleModule fd 0 fun _ o => (Nat.not_lt_zero _ o).elim, hl, fd.1 1, fun u v => by
      simp [fd.2, coeff_mul, Finset.Nat.antidiagonal_succ, coeff_expSeries₂, -coeff_zero_eq_constantCoeff]; ring⟩
variable (hl : IsBoundedHom ⊤ l) {pt : ℂ_[p] → identityComponentPoints l} (hpt : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → (pt z).1.1 = z ∧ ∀ u, (pt z).1.2.1 u = exp (z * l u))
include hl hpt
omit A V in
theorem exists_universal_formalCocycle_basis : ∃ E : Fin (Y.r + 1) → Y.Q → ℂ_[p]⟦X⟧, (∀ m, E m ∈ formalCocycleModule l ∧ E m ∘ Y.x = Pi.single m 1 ∧ ∀ u, E m u ∈ ExponentialSumRing (Set.range l) ∧ (∀ w : ℂ_[p], ‖w‖ < (p : ℝ)⁻¹ → Bd ‖w‖ 1 (E m u)) ∧
    (E m u, fun z => ec ⊤ Y.x (pt z).1.2.1 (Pi.single m 1) u) ∈ k2T p) ∧ ∀ d ∈ formalCocycleModule l, d = ∑ m, d (Y.x m) • E m := by
  choose F F1 F3 _ using fun m u => identityComponentFunctions_germ hl hpt (identityComponentFunctions_of (F := fun _ ψ => ec ⊤ Y.x ψ.1 (Pi.single m 1) u) fun n =>
    let ⟨_, a, f, _, _, _, k⟩ := exponentialLocus_of_charactersFromValues exponentialLogarithm_ec_holds p _ _ _ _ Y.odd Y.r1 Y.fr l m n hl
    ⟨_, inferInstance, a, f u, fun i => overconvergent_of_bound ((k u trivial).1 i) (pow_lt_pow_right₀ rw_p1 n.lt_succ_self), fun z ψ o => ((k u trivial).2.2 z ψ o).2⟩)
  obtain ⟨z0, z1, z2⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
  have ec4 := fun z k => rowFlag_U.2 _ (Pi.single k 1) (pt z).1.2.2.1
  have b := fun k u (w : ℂ_[p]) (y : ‖w‖ < (p : ℝ)⁻¹) => mp_max (F3 k u).1.choose_spec y fun z o => (congrArg _ ((F3 k u).2 z (o.trans_lt y))).trans_le (norm_ec_single_le_one _ _ _)
  have m : ∀ k, F k ∈ formalCocycleModule l := fun k => ⟨fun n => continuous_coeff_of_continuous_series_value z1 n _ 1 (fun u => b k u z0 z2) fun z _ o => (continuousOn_univ.1 (ec4 z k).1.2.1).congr fun u => ((F3 k u).2 z (o.trans z2)).symm,
    fun u v => seriesOnDisc_fst_eq (F3 k _) (add_mem (F3 k u) (mul_mem (exp_mem_seriesOnDisc (hl.2 u trivial)) (F3 k v))) fun z o => ((ec4 z k).1.2.2.2 u trivial v trivial).2.trans (by rw [(hpt z o).2]; rfl)⟩
  have f : ∀ k j, F k (Y.x j) = Pi.single (M := fun _ => ℂ_[p]⟦X⟧) k 1 j := fun k j =>
    (seriesOnDisc_fst_eq (F3 k (Y.x j)) (C_mem_seriesOnDisc (Pi.single (M := fun _ => ℂ_[p]) k 1 j)) fun z _ => congrFun (ec4 z k).2.1 j).trans (by simp [Pi.single_apply, apply_ite C])
  refine ⟨F, fun k => ⟨m k, funext (f k), fun u => ⟨F1 k u, b k u, F3 k u⟩⟩, fun d o => sub_eq_zero.1 ?_⟩
  have o' := sub_mem o (sum_mem (t := Finset.univ) fun k _ => (formalCocycleModule l).smul_mem (d (Y.x k)) (m k))
  generalize e : d - _ = c at o' ⊢
  have : ∀ n a, coeff n (c a) = 0 := fun n => n.strong_induction_on fun n i a => dp_ext rowFlag_U (cocycle_lowest_coeff_of_mem_formalCocycleModule o' n i) (dp_z0 (cocycle_lowest_coeff_of_mem_formalCocycleModule o' n i)) (fun j => by simp [← e, f, Pi.single_apply]) trivial
  exact funext fun a => PowerSeries.ext fun n => this n a
theorem coeff_zero_and_one_row_eq_form_and_corner (g : Fin (Y.r + 1) → ℂ_[p]⟦X⟧) (hg : ∀ m, (g m, fun z => A.yv ⊤ Y.x (pt z).1.2.1 V m) ∈ k2T p) (fd : IsFormalCocycle l d) :
    coeff 0 (g ⬝ᵥ (d ∘ Y.x)) = A.bz 1 (fun y => coeff 0 (d y)) V ∧ coeff 1 (g ⬝ᵥ (d ∘ Y.x)) = A.co 1 l (fun y => coeff 0 (d y)) (fun y => coeff 1 (d y)) V := by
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
  obtain ⟨E, hE, eE⟩ := exists_universal_formalCocycle_basis hl hpt
  have be : ∀ u, Bd 1 1 (ex (μ u)) := fun u => series_bounded_expSeries Fact.out mp_norm_p zero_le_one (by simpa using (nm u).trans q1)
  have dz : ∀ d ∈ formalCocycleModule l, rescale w ∘ d ∈ formalCocycleModule μ := fun d fd => ⟨fun k => by simp only [Function.comp, coeff_rescale]; exact continuous_const.mul (fd.1 k), fun u v => by simp only [Function.comp, fd.2, map_add, map_mul, re]⟩
  have cb : ∀ k u, Bd 1 1 ((rescale w ∘ E k) u) := fun k u n => le_trans (by rw [Function.comp_apply, coeff_rescale, norm_mul, norm_pow, one_pow, mul_one, mul_comm]) (((hE k).2.2 u).2.1 w w1 n)
  have e1 : ex (μ 1) = 1 := by rw [twistedCocycle_one_eq_zero hm, expSeries_zero₃]
  have t1 : ∀ k, cornerJetSeries A V μ (rescale w ∘ E k) = rescale w (g k) := fun k => by
    obtain ⟨⟨M, m⟩, s⟩ := hg k
    have cz := dz _ (hE k).1
    have := (cocycle_continuous_and_map_mul hm).2.1
    refine cornerJetSeries_eq_of_bounded_family A V nm ⟨⟨fun n => by simp only [coeff_expSeries₂]; fun_prop, 1, be⟩, ⟨cz.1, 1, cb k⟩, e1, by simpa only [e1, mul_one, one_mul, left_eq_add] using cz.2 1 1, fun u v => ⟨by simp only [map_mul_of_trivial_cocycle hm, expSeries_add₂], cz.2 u v⟩⟩
      (cb _) (N := M) (fun n => le_trans (by rw [coeff_rescale, norm_mul, norm_pow, one_pow, mul_one, mul_comm]; gcongr) (m n)) fun y o => ?_
    have o' : ‖w * y‖ < (p : ℝ)⁻¹ := ((norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) o.le)).trans_lt w1
    rw [mp_rescale, s _ o', show (fun a => exp (y * μ a)) = _ from funext fun u => (congrArg exp (by rw [eμ]; ring)).trans ((hpt _ o').2 u).symm]
    exact congrArg (A.bz _ · V) (funext fun u => (mp_rescale _ _ _).trans (((hE k).2.2 u).2.2.2 _ o'))
  let T : formalCocycleModule μ →ₗ[ℂ_[p]⟦X⟧] ℂ_[p]⟦X⟧ := ⟨⟨fun f => cornerJetSeries A V μ f, fun f f' => cornerJetSeries_add A V hm f.2 f'.2⟩, fun β f => cornerJetSeries_smul A V hm f.2 β⟩
  have k := congrArg T (show ⟨_, dz d fd⟩ = ∑ k, rescale w (d (Y.x k)) • ⟨_, dz _ (hE k).1⟩ from Subtype.ext (funext fun u => by simpa using congrArg (rescale w) (congrFun (eE d fd) u)))
  simp only [map_sum, map_smul, smul_eq_mul] at k
  replace k : cornerJetSeries A V μ (rescale w ∘ d) = ∑ k, rescale w (d (Y.x k)) * cornerJetSeries A V μ (rescale w ∘ E k) := k
  rw [show g ⬝ᵥ (d ∘ Y.x) = rescale w⁻¹ (cornerJetSeries A V μ (rescale w ∘ d)) by simp [k, t1, rescale_rescale, w0, dotProduct, mul_comm]]
  replace dz := dz d fd
  refine ⟨?_, ?_⟩
  · rw [coeff_rescale, cornerJetSeries, coeff_mk, cocycleFamilyJet_zero]
    simp only [mp_ex, zero_mul, exp_zero, pow_zero, one_mul]
    simp only [mp_at_zero, Function.comp, coeff_rescale, pow_zero, one_mul]
    rfl
  · have := congrFun (congrFun (representationField_intertwine A Y.odd V (isRep_jet_matrix hm dz 1) (isRep_upperTriangular_three (first_order_cocycle_of_isFormalCocycle hl.1 fd)) !![0, w⁻¹, 0; 1, 0, 0; 0, 0, 1] fun u => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, affineMultiplicationMatrix, series_rd_at_zero_eq_coeff, coeff_expSeries₂, coeff_succ_mul_X, coeff_zero_mul_X, coeff_rescale, eμ, -coeff_zero_eq_constantCoeff] <;> field_simp) 0) 2
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Cu.co, cocycleFamilyJet, cornerJetSeries, coeff_rescale, Cu.representationField] using this
end ProPGrothendieck.HyperbolicCurves
