import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.PullbackAnalyticity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.SeriesValues

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Topology
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {l : Q → ℂ_[p]} {θ θ' : ℝ} {φ φ' : CharacterSpace₂ p O → ℂ_[p]} {ζ : CharacterSpace₂ p O} {f f' : ℂ_[p]⟦X⟧}
theorem growth_of_character_sum_bound (c : ℝ) (h : ∀ n : ℕ, ∃ (ι : Type) (_ : Fintype ι) (a : ι → O) (f : ι → ℂ_[p]⟦X⟧), (∀ k, MpB (p ^ n) (f k)) ∧
    ∀ z ψ, IsExponentialOnLine l n z ψ → φ ψ = ∑ k, ψ.1 (a k) * sv (f k) z ∧ ‖φ ψ‖ ≤ c * p ^ (n * θ)) : IsAnalyticAlongLineWithGrowth l θ φ := ⟨c, fun n => by
  obtain ⟨ι, _, a, f, b, h⟩ := h n
  choose R hR M b using b
  obtain ⟨r, r1, r2⟩ := ((eventually_all.2 fun k => Ioc_mem_nhdsGT (hR k)).and self_mem_nhdsWithin).exists
  obtain ⟨N, hN⟩ := Finite.exists_le M
  let e := (Fintype.equivFin ι).symm
  exact ⟨_, a ∘ e, f ∘ e, r, N, r2, fun k => series_bounded_mono (b _) (le_trans (by positivity) (le_of_lt r2)) (r1 _).2 (hN _),
    fun z ψ o => ⟨(h z ψ o).1.trans (e.sum_comp fun k => ψ.1 (a k) * sv (f k) z).symm, (h z ψ o).2⟩⟩⟩
theorem growth_mul₂ (h : IsAnalyticAlongLineWithGrowth l θ φ) (h' : IsAnalyticAlongLineWithGrowth l θ' φ') : IsAnalyticAlongLineWithGrowth l (θ + θ') (φ * φ') := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine growth_of_character_sum_bound (c * c') fun n => ?_
  obtain ⟨s, a, f, R, M, r, b, h⟩ := h n
  obtain ⟨s', a', f', R', M', r', b', h'⟩ := h' n
  refine ⟨Fin s × Fin s', inferInstance, fun k => a k.1 * a' k.2, fun k => f k.1 * f' k.2, fun k => boundedBeyondRadius_mul (by positivity) (overconvergent_of_bound (b _) r) (overconvergent_of_bound (b' _) r'), fun z ψ o => ⟨?_, ?_⟩⟩
  · rw [Pi.mul_apply, (h z ψ o).1, (h' z ψ o).1, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [seriesValue_mul₂ o.1 (overconvergent_of_bound (b _) r) (overconvergent_of_bound (b' _) r'), Subgroup.coe_mul, (ψ.2.1.2.2.2 _ (a i).2 _ (a' j).2).1]; ring
  · rw [Pi.mul_apply, norm_mul, mul_add, Real.rpow_add (one_pos.trans rw_p1), mul_mul_mul_comm]
    exact mul_le_mul (h z ψ o).2 (h' z ψ o).2 (norm_nonneg _) ((norm_nonneg _).trans (h z ψ o).2)
theorem growth_add_of_le (h : IsAnalyticAlongLineWithGrowth l θ φ) (h' : IsAnalyticAlongLineWithGrowth l θ' φ') (le : θ' ≤ θ) : IsAnalyticAlongLineWithGrowth l θ (φ + φ') := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine growth_of_character_sum_bound (c + |c'|) fun n => ?_
  obtain ⟨s, a, f, R, M, r, b, h⟩ := h n
  obtain ⟨s', a', f', R', M', r', b', h'⟩ := h' n
  refine ⟨Fin s ⊕ Fin s', inferInstance, Sum.elim a a', Sum.elim f f', Sum.rec (fun _ => overconvergent_of_bound (b _) r) fun _ => overconvergent_of_bound (b' _) r', fun z ψ o => ⟨?_, ?_⟩⟩
  · rw [Pi.add_apply, (h z ψ o).1, (h' z ψ o).1, Fintype.sum_sum_type]; rfl
  · rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h z ψ o).2 ((h' z ψ o).2.trans (mul_le_mul (le_abs_self _)
      (Real.rpow_le_rpow_of_exponent_le rw_p1.le (by gcongr)) (by positivity) (abs_nonneg _))))
theorem growth_zero_const (c : ℂ_[p]) : IsAnalyticAlongLineWithGrowth l 0 (fun _ : CharacterSpace₂ p O => c) := growth_of_character_sum_bound ‖c‖ fun _ =>
  ⟨Unit, inferInstance, 1, fun _ => C c, fun _ => overconvergent_C c, fun z ψ _ => ⟨by simp [mp_C, ψ.2.1.2.2.1], by simp⟩⟩
theorem coeff_bound_exp_of_isBoundedHom (hl : IsBoundedHom O l) {u : Q} (hu : u ∈ O) : Bd (p : ℝ)⁻¹ 1 (ex (l u)) :=
  series_bounded_expSeries Fact.out mp_norm_p (by positivity) (by rw [inv_mul_cancel_right₀ (one_pos.trans rw_p1).ne']; exact hl.2 u hu)
theorem growth_zero_eval (hl : IsBoundedHom O l) (u : Q) : IsAnalyticAlongLineWithGrowth l 0 fun ψ : CharacterSpace₂ p O => ψ.1 u := by
  by_cases hu : u ∈ O
  swap
  · convert growth_zero_const (l := l) (O := O) 0 with ψ
    exact ψ.2.2 u hu
  refine growth_of_character_sum_bound 1 fun n => ⟨Unit, inferInstance, fun _ => ⟨u, hu⟩, 1, fun _ => overconvergent_one, fun z ψ o => ⟨by simp [mp_one], ?_⟩⟩
  have p1 := rw_p1 (p := p)
  rw [mul_zero, Real.rpow_zero, mul_one, ← pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero (n + 2) (Fact.out : p.Prime).ne_zero), ← norm_pow, o.2 u hu, ← mp_ex]
  refine mp_le (coeff_bound_exp_of_isBoundedHom hl hu) ?_
  rw [norm_mul, norm_pow, mp_norm_p]
  refine (mul_le_mul_of_nonneg_left o.1 (by positivity)).trans ?_
  rw [pow_add, mul_right_comm, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul, pow_two]
  exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ p1.le)
theorem wt_zero_of_mem_la (hl : IsBoundedHom O l) (h : φ ∈ AnalyticFunctionAlgebra₂ p O) : IsAnalyticAlongLineWithGrowth l 0 φ := by
  induction h using Algebra.adjoin_induction with
  | mem _ h => exact h l hl
  | algebraMap c => exact growth_zero_const c
  | add _ _ _ _ a b => exact growth_add_of_le a b le_rfl
  | mul _ _ _ _ a b => simpa using growth_mul₂ a b
theorem growth_neg_comp_inv (hl : IsBoundedHom O l) (h : IsAnalyticAlongLineWithGrowth l θ φ) (i : CharacterSpace₂ p O → CharacterSpace₂ p O) (hi : ∀ ψ u, (i ψ).1 u = ψ.1 u⁻¹) : IsAnalyticAlongLineWithGrowth (-l) θ (φ ∘ i) := by
  obtain ⟨c, h⟩ := h
  refine ⟨c, fun n => ?_⟩
  obtain ⟨s, a, f, R, M, r, b, h⟩ := h n
  refine ⟨s, a⁻¹, f, R, M, r, b, fun z ψ o => ?_⟩
  simpa [hi] using h z (i ψ) ⟨o.1, fun u hu => by
    have := (hl.1.2.2.2 u hu _ (inv_mem hu)).2
    rw [mul_inv_cancel, twistedCocycle_one_eq_zero hl.1, Pi.one_apply, one_mul] at this
    rw [hi, o.2 _ (inv_mem hu), Pi.neg_apply, neg_eq_of_add_eq_zero_left this.symm]⟩
theorem zc_exp_mul_zero_of_norm_lt (hl : IsBoundedHom O l) {z : ℂ_[p]} (hz : ‖z‖ < (p : ℝ)⁻¹) : NodalCurveWithGroup.IsCharacterCocyclePair O (fun u => NormedSpace.exp (z * l u)) 0 :=
  twistedCocycle_zero (twistedCocycle_of_isBoundedSeriesCocycle (c := 0) (M := 0) ⟨hl.1, fun _ => continuousOn_const, fun u hu =>
    ⟨by rw [inv_mul_cancel_right₀ (one_pos.trans rw_p1).ne']; exact hl.2 u hu, series_bounded_zero le_rfl, by simp⟩⟩ hz)
theorem map_pow_and_exp_pow_of_isBoundedHom (hl : IsBoundedHom O l) {z : ℂ_[p]} (hz : ‖z‖ < (p : ℝ)⁻¹) {u : Q} (hu : u ∈ O) (k : ℕ) : l (u ^ k) = k * l u ∧ NormedSpace.exp (z * l u) ^ k = NormedSpace.exp (z * l (u ^ k)) := by
  induction k with
  | zero => simp [twistedCocycle_one_eq_zero hl.1]
  | succ k ih =>
    refine ⟨by rw [pow_succ, (hl.1.2.2.2 _ (pow_mem hu k) u hu).2, ih.1]; simp [add_mul], ?_⟩
    rw [pow_succ, pow_succ, ih.2]
    exact ((zc_exp_mul_zero_of_norm_lt hl hz).2.2.2 _ (pow_mem hu k) u hu).1.symm
theorem exists_character_eq_mul_exp (hl : IsBoundedHom O l) (ζ : CharacterSpace₂ p O) {z : ℂ_[p]} (hz : ‖z‖ < (p : ℝ)⁻¹) : ∃ ψ : CharacterSpace₂ p O, ∀ u, ψ.1 u = ζ.1 u * NormedSpace.exp (z * l u) := by
  have e := zc_exp_mul_zero_of_norm_lt hl hz
  refine ⟨⟨fun u => ζ.1 u * NormedSpace.exp (z * l u), ⟨ζ.2.1.1.mul e.1, continuousOn_const, by simp only [ζ.2.1.2.2.1, twistedCocycle_one_eq_zero hl.1]; simp, fun a ha b hb => ⟨?_, by simp⟩⟩,
    fun u hu => by simp only [ζ.2.2 u hu, zero_mul]⟩, fun _ => rfl⟩
  have := (e.2.2.2 a ha b hb).1
  simp only [(ζ.2.1.2.2.2 a ha b hb).1] at this ⊢
  rw [this]; ring
theorem gj_unique (hl : IsBoundedHom O l) (h : IsGermAt l ζ φ f) (h' : IsGermAt l ζ φ f') : f = f' := by
  have p0 : 0 < (p : ℝ)⁻¹ := inv_pos.2 (one_pos.trans rw_p1)
  refine powerSeries_eq_of_seriesValue_eq_near_zero ⟨_, p0, h.1⟩ ⟨_, p0, h'.1⟩ p0 fun z hz => ?_
  obtain ⟨ψ, e⟩ := exists_character_eq_mul_exp hl ζ hz
  exact (h.2 z ψ hz fun u _ => e u).symm.trans (h'.2 z ψ hz fun u _ => e u)
theorem exists_isGermAt_sum_exp_mul (hl : IsBoundedHom O l) (h : IsAnalyticAlongLineWithGrowth l θ φ) (t : Tr ζ) (R : ℝ) : ∃ (s : ℕ) (a : Fin s → l '' O) (f : Fin s → ℂ_[p]⟦X⟧) (M : ℝ), (∀ k, Bd R M (f k)) ∧ IsGermAt l ζ φ (∑ k, ex (a k).1 * f k) := by
  have p1 := rw_p1 (p := p)
  obtain ⟨c, h⟩ := h
  obtain ⟨m, t⟩ := t
  obtain ⟨n, n1, n2⟩ := ((eventually_ge_atTop m).and ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_ge_atTop |R|)).exists
  obtain ⟨s, a, f, r, M, hr, b, h⟩ := h n
  have r2 : (p : ℝ)⁻¹ ≤ p ^ n := (inv_le_one_of_one_le₀ p1.le).trans (one_le_pow₀ p1.le)
  obtain ⟨N, hN⟩ := Finite.exists_le fun k => ‖ζ.1 (a k)‖ * M
  have b' : ∀ k (ρ : ℝ), 0 ≤ ρ → ρ ≤ p ^ n → Bd ρ |N| (ζ.1 (a k) • f k) := fun k ρ a b'' => series_bounded_mono (series_bounded_smul _ (b k)) a (b''.trans hr.le) ((hN k).trans (le_abs_self _))
  have b2 : ∀ k, Bd (p : ℝ)⁻¹ |N| (ex (l (a k)) * ζ.1 (a k) • f k) := fun k => bd_one_mul (by positivity) (coeff_bound_exp_of_isBoundedHom hl (a k).2) (b' k _ (by positivity) r2)
  refine ⟨s, fun k => ⟨l (a k), _, (a k).2, rfl⟩, fun k => ζ.1 (a k) • f k, |N|, fun k i => le_trans (by rw [← abs_pow]; gcongr; exact le_abs_self _) (b' k _ (abs_nonneg R) n2 i),
    ⟨_, series_bounded_sum _ _ (by positivity) (abs_nonneg N) fun k _ => b2 k⟩, fun z ψ hz e => ?_⟩
  rw [(h z ψ ⟨hz.le.trans r2, fun u hu => ?_⟩).1, seriesValue_sum le_rfl _ fun k _ => overconvergent_of_bound (b2 k) hz]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [mp_mul (coeff_bound_exp_of_isBoundedHom hl (a k).2) (b' k _ (by positivity) r2) hz, mp_smul, mp_ex, e _ (a k).2]; ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le n1
    rw [e u hu, mul_pow, (map_pow_and_exp_pow_of_isBoundedHom hl hz hu _).2, (map_pow_and_exp_pow_of_isBoundedHom hl hz hu _).1, add_assoc, pow_add p, pow_mul, t u hu, one_pow, one_mul]
    congr 1; push_cast; ring
end
theorem ringLawsAndGerms_of (_ec : CharactersCocyclesFromValues) : RingLawsAndGerms := by
  intro p _ Q _ _ _ _ _ _ O r x _ _ _
  have p0 : 0 < (p : ℝ)⁻¹ := inv_pos.2 (one_pos.trans rw_p1)
  refine ⟨fun u => Algebra.subset_adjoin fun l hl => growth_zero_eval hl u, fun l hl => ⟨fun _ => wt_zero_of_mem_la hl, fun θ φ h => ⟨fun _ _ h' => ⟨growth_mul₂ h h', growth_add_of_le h h'⟩, growth_neg_comp_inv hl h, fun ζ t => ⟨?_, fun f g => ⟨?_, ?_, ?_⟩⟩⟩⟩⟩
  · obtain ⟨_, _, _, _, -, g⟩ := exists_isGermAt_sum_exp_mul hl h t 0
    exact ⟨_, g, fun _ g' => gj_unique hl g' g⟩
  · refine Subring.subset_closure fun R => ?_
    obtain ⟨s, a, f', M, b, g'⟩ := exists_isGermAt_sum_exp_mul hl h t R
    exact ⟨s, a, f', M, b, gj_unique hl g g'⟩
  · rw [g.2 0 ζ (by rwa [norm_zero]) (by simp), mp_at_zero]
  · rintro φ' f' ⟨⟨M', b'⟩, g'⟩
    obtain ⟨⟨M, b⟩, g⟩ := g
    exact ⟨⟨⟨_, series_bounded_add p0.le (series_bounded_mono b p0.le le_rfl (le_max_left _ _)) (series_bounded_mono b' p0.le le_rfl (le_max_right _ _))⟩,
      fun z ψ hz e => by rw [Pi.add_apply, g z ψ hz e, g' z ψ hz e, mp_add b b' hz]⟩,
      ⟨_, series_bounded_mul p0.le b b'⟩, fun z ψ hz e => by rw [Pi.mul_apply, g z ψ hz e, g' z ψ hz e, mp_mul b b' hz]⟩
end ProPGrothendieck.HyperbolicCurves
