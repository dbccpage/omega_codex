import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.SmallRepresentations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.UniversalCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.BoundedTraces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Analyticity.Existence

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {e c : Y.Q → ℂ_[p]⟦X⟧}
variable (c) in
def isBoundedContinuousSeriesFamily : Prop := (∀ k, Continuous fun a => coeff k (c a)) ∧ ∃ K, ∀ a, Bd 1 K (c a)
variable (e c) in
def isCocycleFamilyOnUnitDisc : Prop := isBoundedContinuousSeriesFamily e ∧ isBoundedContinuousSeriesFamily c ∧ e 1 = 1 ∧ c 1 = 0 ∧ ∀ a b, e (a * b) = e a * e b ∧ c (a * b) = c a + e a * c b
theorem continuous_rd_of_bounded_family (H : isBoundedContinuousSeriesFamily c) {y : ℂ_[p]} (hy : ‖y‖ < 1) (K i : ℕ) : Continuous fun a => truncatedSeriesCoordinate K y i (c a) := by
  obtain ⟨a, M, b⟩ := H
  unfold truncatedSeriesCoordinate; split_ifs
  · exact a i
  · exact continuousOn_univ.1 (continuousOn_seriesValue_of_bounded (c := fun a => powerSeriesTail K (c a)) (fun k => by simpa [powerSeriesTail] using a (k + K)) (fun a _ => bd_seriesTail (b a) K) hy)
theorem isCocycleFamilyOnUnitDisc_smul (H : isCocycleFamilyOnUnitDisc e c) (β : ℂ_[p]) : isCocycleFamilyOnUnitDisc e fun a => β • c a := ⟨H.1, ⟨fun k => (H.2.1.1 k).const_smul β, _, fun a => series_bounded_smul β (H.2.1.2.choose_spec a)⟩, H.2.2.1,
  by simp [H.2.2.2.1], fun a b => ⟨(H.2.2.2.2 a b).1, by simp [H.2.2.2.2]⟩⟩
theorem cocycle_sv_of_cocycleFamily (H : isCocycleFamilyOnUnitDisc e c) {y : ℂ_[p]} (hy : ‖y‖ < 1) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (fun a => sv (e a) y) fun a => sv (c a) y := by
  obtain ⟨⟨a, _, b⟩, ⟨a', _, b'⟩, e1, -, m⟩ := H
  exact ⟨continuousOn_seriesValue_of_bounded (fun k => (a k).continuousOn) (fun a _ => b a) hy, continuousOn_seriesValue_of_bounded (fun k => (a' k).continuousOn) (fun a _ => b' a) hy, by simp only [e1, mp_one], fun u _ v _ => by
    simp only [m, mp_mul (b u) (b v) hy, mp_add (b' u) (series_bounded_mul zero_le_one (b u) (b' v)) hy, mp_mul (b u) (b' v) hy, and_self]⟩
variable {Z : ClosedCurveField p} (A : Cu Z Y.Q)
theorem jetRepresentation_continuous_on_unitDisc (H : isCocycleFamilyOnUnitDisc e c) {y : ℂ_[p]} (hy : ‖y‖ < 1) (K : ℕ) (N : OpenSubgroup Y.Q) : IsUnramifiedContinuousRep Z A.t A.B (co_sub A.mp N.toSubgroup) fun s => affineMultiplicationMatrix K y (K + 1) (e (A.π s)) (c (A.π s)) := by
  obtain ⟨⟨a, _, b⟩, ⟨a', _, b'⟩, e1, c1, m⟩ := id H
  refine co_rc A.mp N (ρ := fun a => affineMultiplicationMatrix K y (K + 1) (e a) (c a)) (continuous_pi fun i => continuous_pi fun j => ?_).continuousOn (by simp only [e1, c1, affineMultiplicationMatrix_one]) fun u _ v _ => by
    simp only [affineMultiplicationMatrix_mul (b u) (b' u) (b v) (b' v) hy (.inl ⟨le_rfl, rfl⟩), m]
  simp only [affineMultiplicationMatrix, Matrix.of_apply]
  split_ifs
  · refine continuous_rd_of_bounded_family ⟨fun k => ?_, _, fun u => series_bounded_mul zero_le_one (b u) (coeff_bound_X_pow _)⟩ hy _ _
    simp only [coeff_mul_X_pow']
    split_ifs
    exacts [a _, continuous_const]
  exacts [continuous_rd_of_bounded_family H.2.1 hy _ _, continuous_const, continuous_const]
variable (e c) in
def daT (V : A.P) (K : ℕ) (y : ℂ_[p]) (i : Fin (K + 1)) : ℂ_[p] := th Z A.t (fun s => affineMultiplicationMatrix K y (K + 1) (e (A.π s)) (c (A.π s))) V i.castSucc (Fin.last _)
theorem jetField_smul_eq_sum (H : isCocycleFamilyOnUnitDisc e c) (V : A.P) (β : ℂ_[p]) {K L : ℕ} {z w : ℂ_[p]} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (r : L ≤ K ∧ w = z ∨ L < K ∧ w = 0) :
    daT e (fun a => β • c a) A V L w (Fin.last L) = β * ∑ j : Fin (K + 1), truncatedSeriesCoordinate L w L (X ^ (j : ℕ)) * daT e c A V K z j := by
  obtain ⟨⟨-, _, b⟩, ⟨-, _, b'⟩, -⟩ := id H
  have o : Bd 1 _ (β • 1 : ℂ_[p]⟦X⟧) := series_bounded_smul β series_bounded_one
  have := congrFun (congrFun ((fieldNaturality_holds p Z Y.odd _ _ _ _ _ (jetRepresentation_continuous_on_unitDisc A H hz K ⊤) V V.2).1 _ _ _ (affineMultiplicationMatrix L w (K + 1) (β • 1) 0) (jetRepresentation_continuous_on_unitDisc A (isCocycleFamilyOnUnitDisc_smul H β) hw L ⊤) (gm_of_forall fun s => by
    rw [affineMultiplicationMatrix_mul o (series_bounded_zero le_rfl) (b _) (b' _) hw r, affineMultiplicationMatrix_mul (b _) (series_bounded_smul β (b' _)) o (series_bounded_zero le_rfl) hw (.inl ⟨le_rfl, rfl⟩)]
    simp)) (Fin.last L).castSucc) (Fin.last _)
  have u : ∀ m : Fin (L + 1), (m : ℕ) ≤ L := fun m => Nat.lt_succ_iff.1 m.2
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := L + 1)] at this
  simpa only [daT, affineMultiplicationMatrix, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, Fin.is_lt, u, if_true, lt_irrefl, if_false, Nat.not_succ_le_self, le_refl, series_rd_zero, one_mul, mul_one,
    zero_mul, mul_zero, add_zero, zero_add, Finset.sum_const_zero, smul_mul_assoc, series_rd_smul, Finset.mul_sum, mul_assoc] using this.symm
theorem jetField_zero_eq_form (V : A.P) (y : ℂ_[p]) : daT e c A V 0 y (Fin.last 0) = A.bz (fun a => sv (e a) y) (fun a => sv (c a) y) V := by
  have : (fun s => affineMultiplicationMatrix 0 y 1 (e (A.π s)) (c (A.π s))) = fun s => !![sv (e (A.π s)) y, sv (c (A.π s)) y; 0, 1] := by
    funext s; ext i j
    fin_cases i <;> fin_cases j <;> simp [affineMultiplicationMatrix, series_rd_order_zero_eq_seriesValue] <;> rfl
  rw [daT, this]; rfl
theorem norm_second_difference_le (un : SmallRepresentationBound) (V : A.P) : ∃ δ > (0 : ℝ), ∀ N : OpenSubgroup Y.Q, ∃ M : ℝ, ∀ e c : Y.Q → ℂ_[p]⟦X⟧, isCocycleFamilyOnUnitDisc e c → (∀ a ∈ N, Bd 1 δ (e a - 1) ∧ Bd 1 1 (c a)) → ∀ y : ℂ_[p], ‖y‖ < 1 →
    ‖daT e c A V 0 y (Fin.last 0) - daT e c A V 0 0 (Fin.last 0) - y * daT e c A V 1 0 (Fin.last 1)‖ ≤ ‖y‖ ^ 2 * M := by
  obtain ⟨δ, d0, H⟩ := un p Z Y.odd
  obtain ⟨b, b0, hb⟩ := NormedField.exists_norm_lt ℂ_[p] d0
  refine ⟨δ, d0, fun N => ?_⟩
  obtain ⟨M, hM⟩ := H A.t A.B (co_sub A.mp N.toSubgroup) 4 (fun s hs => A.mp.ft hs.1) V V.2
  refine ⟨‖b⁻¹‖ * M, fun e c F s y hy => ?_⟩
  have F' := isCocycleFamilyOnUnitDisc_smul F b
  have t := hM _ (jetRepresentation_continuous_on_unitDisc A F' hy 2 N) (fun u hu => am_norm (s _ hu.2).1 (series_bounded_mono (series_bounded_smul b (s _ hu.2).2) zero_le_one le_rfl (by linarith)) hy) (Fin.last 2).castSucc (Fin.last _)
  have k := fun L w => jetField_smul_eq_sum A F' V b⁻¹ (K := 2) (L := L) (w := w) hy
  simp only [inv_smul_smul₀ (norm_pos_iff.1 b0)] at k
  rw [k 0 y hy (by simp), k 0 0 (by simp) (by simp), k 1 0 (by simp) (by simp)]
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t (norm_nonneg _)) (by positivity))
  rw [← norm_pow, ← norm_mul, ← norm_mul]
  congr 1
  simp only [series_rd_order_zero_eq_seriesValue, seriesValue_X_pow, series_rd_at_zero_eq_coeff le_rfl, coeff_X_pow]
  simp [daT, Fin.sum_univ_three]; ring
theorem kv_eq_jv_smul_sub_and_norm_le_one {h : ℕ} (i j k : Ix h) (D : Ix h → ℂ_[p]⟦X⟧) : kv i j D k = (standardSymplecticMatrix₃ j k : ℂ_[p]) • D i - (standardSymplecticMatrix₃ i k : ℂ_[p]) • D j ∧ ‖(standardSymplecticMatrix₃ j k : ℂ_[p])‖ ≤ 1 := by
  obtain ⟨m, a⟩ := exists_int_symplecticDual_eq j k
  obtain ⟨m', a'⟩ := exists_int_symplecticDual_eq i k
  simp only [kv, Pi.sub_apply, Pi.smul_apply, a, a', smul_eq_mul, Int.cast_smul_eq_zsmul, zsmul_eq_mul, mul_comm, true_and]
  exact IsUltrametricDist.norm_intCast_le_one _ _
theorem exists_koszul_cocycle_family (qe : CharacterDiscOfFreeGroup) (S : NodalCurveWithGroup p Y.Q Y.g) {h : ℕ} {x : Ix h → Y.Q} (hx : Y.IsSurfaceSystemOf ⊤ x) (ch : SubgroupLayerCondition (⊤ : Subgroup Y.Q)) (i j) {μ : Y.Q → ℂ_[p]} (hm : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 μ) (nm : ∀ a, ‖μ a‖ * p ≤ 1)
    (ψ : CharacterSpace₂ p (⊤ : Subgroup Y.Q)) : ∃ c, isCocycleFamilyOnUnitDisc (fun a => ψ.1 a • ex (μ a)) c ∧ (∀ a, Bd 1 1 (c a)) ∧ (∀ k, coeff 1 (c (x k)) = kv i j ((ψ.1 * μ) ∘ x) k) ∧
      ∀ y : ℂ_[p], ‖y‖ < 1 → (fun a => sv (c a) y) = kc ⊤ x i (fun a => ψ.1 a * exp (y * μ a)) j := by
  have p0 := zero_lt_one.trans (rw_p1 (p := p))
  have n1 := ((qe p Y S _ h x hx ch).1 _).2 ⟨ψ, rfl⟩
  have be : ∀ a, Bd 1 1 (ex (μ a)) := fun a => series_bounded_expSeries Fact.out mp_norm_p zero_le_one (by simpa using nm a)
  have bd : ∀ k, Bd 1 1 (ψ.1 (x k) • ex (μ (x k)) - 1) := fun k => series_bounded_sub zero_le_one (bd_smul_le (norm_le_one_of_norm_sub_one_lt_one norm_one.le (n1 k)) (be _)) series_bounded_one
  have mc : Continuous μ := continuousOn_univ.1 hm.2.1
  have pc : Continuous ψ.1 := continuousOn_univ.1 ψ.2.1.1
  have mm : ∀ a b, μ (a * b) = μ a + μ b := fun a b => by simpa using (hm.2.2.2 a trivial b trivial).2
  obtain ⟨o, z, ez, sf⟩ := id hx
  have : CompactSpace (⊤ : Subgroup Y.Q) := isCompact_iff_compactSpace.1 isCompact_univ
  obtain ⟨χ, c, a1, a2, a3, a4, a5⟩ := exists_bounded_series_cocycle (exists_index_eq_prime_pow_of_isOpen Y _ o) sf (μ ∘ x) (ψ.1 ∘ x) (fun a => μ a) 1 1 (kv i j fun k => ψ.1 (x k) • ex (μ (x k)) - 1) one_pos zero_le_one
    (by rw [mul_one, ← le_div_iff₀ p0]; exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (le_div_iff₀ p0).2 (nm _)) n1
    (fun k => by rw [(kv_eq_jv_smul_sub_and_norm_le_one i j k _).1]; exact series_bounded_sub zero_le_one (bd_smul_le (kv_eq_jv_smul_sub_and_norm_le_one i j k 0).2 (bd i)) (bd_smul_le (kv_eq_jv_smul_sub_and_norm_le_one i i k 0).2 (bd j)))
    ((symplecticForm_koszulVector _ _ i j).trans (by simp only [Function.comp]; ring)) (mc.comp continuous_subtype_val) (fun a b => mm a b) fun k => by simp [ez]
  have ic : Continuous fun a : Y.Q => (⟨a, trivial⟩ : (⊤ : Subgroup Y.Q)) := continuous_id.subtype_mk _
  have xz : ∀ k, (⟨x k, trivial⟩ : (⊤ : Subgroup Y.Q)) = z k := fun k => Subtype.ext (ez k)
  have eχ : ∀ a, χ ⟨a, trivial⟩ = ψ.1 a := fun a => (((systemsCocyclesSecondHomology_holds p Y ⊤).2 h x hx).2.2.1 (fun a => χ ⟨a, trivial⟩) 0 ψ.1 0 ⟨(a1.comp ic).continuousOn, continuousOn_const, a3,
    fun u _ v _ => ⟨((a5 ⟨u, trivial⟩).2.1 ⟨v, trivial⟩).1, by simp⟩⟩ ψ.2.1 (funext fun k => by simp only [Function.comp, xz, (a4 k).1])).1 trivial
  have cm : ∀ u v, c ⟨u * v, trivial⟩ = c ⟨u, trivial⟩ + ψ.1 u • ex (μ u) * c ⟨v, trivial⟩ := fun u v => eχ u ▸ ((a5 ⟨u, trivial⟩).2.1 ⟨v, trivial⟩).2
  have e1 : ψ.1 1 • ex (μ 1) = 1 := by rw [ψ.2.1.2.2.1, twistedCocycle_one_eq_zero hm, expSeries_zero₃, one_smul]
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn pc.continuousOn
  have F : isCocycleFamilyOnUnitDisc (fun a => ψ.1 a • ex (μ a)) fun a => c ⟨a, trivial⟩ := ⟨⟨fun k => by simp only [coeff_smul, coeff_expSeries₂]; fun_prop, K, fun a =>
      series_bounded_mono (series_bounded_smul _ (be a)) zero_le_one le_rfl (by simpa using hK a trivial)⟩, ⟨fun k => (a2 k).comp ic, 1, fun a => (a5 _).1⟩, e1, by simpa [e1] using cm 1 1,
    fun u v => ⟨by simp only [(ψ.2.1.2.2.2 u trivial v trivial).1, mm, expSeries_add₂, smul_mul_smul_comm], cm u v⟩⟩
  refine ⟨_, F, fun a => (a5 _).1, fun k => ?_, fun y hy => funext fun a => ?_⟩
  · simp only [xz, (a4 k).2, (kv_eq_jv_smul_sub_and_norm_le_one i j k _).1]
    simp [kv, coeff_expSeries₂, coeff_one, mul_comm]
  have zc := cocycle_sv_of_cocycleFamily F hy
  simp only [mp_smul, mp_ex] at zc
  have q := kc_cocycle_and_comp_eq_kv qe S hx ch (twistedCocycle_zero zc) i j
  refine twisted_cocycle_eqOn_of_comp_eq hx zc q.1 (q.2.symm ▸ funext fun k => ?_) trivial
  have m := fun k => overconvergent_of_bound (bd k) hy
  simp only [Function.comp, xz, (a4 k).2, (kv_eq_jv_smul_sub_and_norm_le_one i j k _).1, seriesValue_sub le_rfl (boundedBeyondRadius_smul _ (m _)) (boundedBeyondRadius_smul _ (m _)), mp_smul,
    seriesValue_sub le_rfl (boundedBeyondRadius_smul _ (overconvergent_of_bound (be _) hy)) overconvergent_one, mp_one, mp_ex]
  simp [kv, mul_comm]
end ProPGrothendieck.HyperbolicCurves
