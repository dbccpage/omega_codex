import Gln.GaussianModel.FiniteCovers.Averages.AveragesOverPlaces

noncomputable section
namespace FiniteCoverTheory.MarkedPlaceFamily
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Set GaussianFoundations.Places Filter Topology GaussianFoundations.Motives.RampLaws
open GaussianFoundations.Motives.Averages (IsGain IsSteps rampExcess_mem)
open GaussianFoundations.SlidingFunctions.Averages (bddReal_excess exists_samples)
open scoped ENNReal

variable {L : Lin} [World L] [Sheaves L] [Places L] {Ω : Type} [MeasurableSpace Ω] (M : MarkedPlaceFamily L Ω) {m m' : Ω → L.SubspaceFlag} {c : Ω → ℝ} {y z R : L.SubspaceFlag}
  {S : Set Site} {C : Set L.SubspaceFlag}

theorem avg_congr (e : ∀ᵐ ω ∂M.μ, m ω = m' ω) : M.avg m = M.avg m' := by
  unfold avg; congr 2; ext y
  exact congrArg (· - _) (integral_congr_ae (e.mono fun ω e => by simp [e]))

section
variable (h : BddFlags m)
include h

theorem le_pair (n : z.In (Neutral ·)) : ∫ ω, pair (m ω) z ∂M.μ ≤ pair (M.avg m) z :=
  (integral_mono (h.pair (.const z)).integrable (M.integrable_resp h z) fun _ => pair_le_rampPairing ..).trans <| by
    simpa [height_eq_zero.2 n, gain, resp] using (M.isAverage h).le (y := z)

theorem resp_le_mul (z) : M.resp m z ≤ (∫ ω, ‖m ω‖ ∂M.μ) * ‖z‖ := by
  rw [← integral_mul_const]
  exact integral_mono (integrable_resp M h _) (h.norm.integrable.mul_const _) fun _ => le_of_abs_le (abs_rampPairing_le ..)

theorem resp_four (k : BddFlags m') (Y Y') :
    M.resp m Y - M.resp m' Y - M.resp m Y' + M.resp m' Y' ≤ (∫ ω, d2 (m ω) (m' ω) ∂M.μ) * d2 Y Y' := by
  have i := integrable_resp M h
  have j := integrable_resp M k
  have c := integral_mono ((((i Y).sub (j Y)).sub (i Y')).add (j Y')) ((h.d2 k).integrable.mul_const (d2 Y Y'))
    fun _ => (le_of_abs_le (response_four_point ..)).trans (mul_le_mul_of_nonneg_right (rampDist_le_l2Dist ..) (by simp))
  rwa [integral_add' (((i Y).sub (j Y)).sub (i Y')) (j Y'), integral_sub' ((i Y).sub (j Y)) (i Y'), integral_sub' (i Y) (j Y), integral_mul_const] at c

theorem gain_four (k : BddFlags m') (Y Y') :
    M.gain m Y - M.gain m' Y - M.gain m Y' + M.gain m' Y' ≤ (∫ ω, d2 (m ω) (m' ω) ∂M.μ) * d2 Y Y' := by
  unfold gain; linarith [M.resp_four h k Y Y']

theorem norm_le : ‖M.avg m‖ ≤ ∫ ω, ‖m ω‖ ∂M.μ := (M.isAverage h).norm_le (integral_nonneg fun _ => Flag.norm_nonneg _)
  ((sub_le_self _ (div_nonneg ENNReal.toReal_nonneg M.pos.le)).trans (M.resp_le_mul h _))

theorem height_le : (M.avg m).height.toReal ≤ M.scale * (∫ ω, ‖m ω‖ ∂M.μ) ^ 2 / 4 := by
  rw [mul_div_assoc, ← div_le_iff₀' M.pos]
  have := (M.isAverage h).eq
  rw [gain] at this; linarith [M.resp_le_mul h (M.avg m), sq_nonneg (2 * ‖M.avg m‖ - ∫ ω, ‖m ω‖ ∂M.μ)]

theorem d2_le (k : BddFlags m') : d2 (M.avg m) (M.avg m') ≤ ∫ ω, d2 (m ω) (m' ω) ∂M.μ :=
  (M.isAverage h).d2_le (M.isAverage k) (integral_nonneg fun _ => d2_nonneg ..) (M.gain_four h k ..)

theorem excess_le (k : BddFlags m') (j : BddReal c) :
    excess (M.avg m) (M.avg m') (∫ ω, c ω ∂M.μ) ≤ ∫ ω, excess (m ω) (m' ω) (c ω) ∂M.μ := by
  have h' := k
  have I := integrable_sumRampPairing M h k j
  have i := j.integrable (μ := M.μ)
  have a := (isGain M h).shift_le (c := 0) (isGain_sum M h k j) fun X Z l => by
    have g := integrable_resp M h
    rw [zero_mul, add_zero, resp, resp, ← integral_sub (g _) (g _), ← integral_sub (I _) (I _)]
    exact integral_mono ((g _).sub (g _)) ((I _).sub (I _)) fun _ => (le_sumRampPairing_sub _ _ _ _ _ l).1
  have b := (isGain M h').shift_le (c := ∫ ω, c ω ∂M.μ) (isGain_sum M h k j) fun X Z l => by
    have g := integrable_resp M h'
    rw [resp, resp, ← integral_sub' (g _) (g _), ← integral_sub (I _) (I _), ← integral_mul_const, ← integral_add ((g _).sub (g _)) (i.mul_const _)]
    exact integral_mono (((g _).sub (g _)).add (i.mul_const _)) ((I _).sub (I _)) fun _ => (le_sumRampPairing_sub _ _ _ _ _ l).2
  have l := mean_mono (sup_le a b)
  rw [shift_zero, ← avg_eq M h, ← avg_eq M h', mean_sup_shift, IsGain.mean_flag, mean_eq M h'] at l
  have e := bddReal_excess h k j
  replace l := l.trans (integral_mono (I _) ((k.mean.add j).add e).integrable fun _ => (sumRampPairing_top ..).trans_le (add_le_add le_rfl (rampExcess_mem ..).2))
  rw [integral_add (k.mean.add j).integrable e.integrable, integral_add k.mean.integrable i] at l
  simpa using l

theorem dist_le (k : BddFlags m') : dist (M.avg m) (M.avg m') ≤ ∫ ω, dist (m ω) (m' ω) ∂M.μ := by
  simp only [RampLaws.dist_eq_excess]
  rw [integral_add (bddReal_excess h k (.const 0)).integrable (bddReal_excess k h (.const 0)).integrable]
  simpa using add_le_add (M.excess_le h k (.const 0)) (M.excess_le k h (.const 0))

theorem map_eq {f : Flag.Map (L.Sub Unit) (L.Sub Unit)} (e : f.IsSpec) (onto : Function.Surjective f) (b : ∀ X, Bdl (f X) ↔ Bdl X)
    (k : ∀ X, Bdl X → ht (f X) = ht X) (r : ∀ v a (y z : L.SubspaceFlag), response v a (y.map f) (z.map f) = response v a y z) :
    M.avg (fun ω => (m ω).map f) = (M.avg m).map f := by
  refine avg_eq_of_steps M (⟨((continuous_flagMap f e).comp_stronglyMeasurable h.1 :), by simpa only [e.norm] using h.2⟩) fun t => ?_
  obtain ⟨y, l⟩ := isSteps M h t
  refine ⟨(b _).2 y, onto.forall.2 fun X x => ?_⟩
  rw [b] at x
  simpa only [resp, map_apply, ← map_ind, r, k _ x, k _ y, e.rk_eq] using l X x

theorem perm_eq (g) : M.avg (fun ω => (m ω).map (.ofEmb (perm g))) = (M.avg m).map (.ofEmb (perm g)) :=
  map_eq M h (Map.isEmb_ofEmb _).toIsSpec (fun X => ⟨perm g⁻¹ X, by simp⟩) (by simp) (fun _ => ht_perm g) fun v a => rampPairing_perm v a g

theorem on_of {S} (o : ∀ ω, (m ω).In (On S ·)) : (M.avg m).In (On S ·) := fun t => by
  obtain ⟨A, a, n, d⟩ := (StronglyMeasurable.isSeparable_range h.1).exists_countable_dense_subset
  choose! T l c i using fun y (k : y ∈ A) => In.exists_countable (y := y.1) (S := S) (by obtain ⟨ω, rfl⟩ := a k; exact o ω)
  refine ⟨_, iUnion₂_subset l, n.biUnion c, fun g e => ?_⟩
  have k (ω) : (m ω).map (.ofEmb (perm g)) = m ω := congrArg Sq.val <|
    EqOn.closure (fun y k => Sq.ext ((i y k).perm_eq fun x m => e x (mem_biUnion k m))) (continuous_flagMap _ (Map.isEmb_ofEmb (perm g)).toIsSpec) continuous_id (d ⟨ω, rfl⟩)
  simpa [k] using DFunLike.congr_fun (perm_eq M h g).symm t

theorem aut_eq (τ : Aut L) : M.avg (fun ω => τ • m ω) = τ • M.avg m :=
  M.map_eq h (Aut.isEmb τ).toIsSpec (MulAction.surjective τ) (fun _ => Aut.bundle_smul_iff₂ τ) (fun _ => Aut.ht_smul τ) fun v a => rampPairing_aut v a τ

theorem d2_add_smul_sq (n : R.In (Neutral ·)) (i : BddReal c) (p : ∀ ω, 0 ≤ c ω) {ε : ℝ} (e : ∫ ω, c ω ∂M.μ = ε) :
    d2 (M.avg fun ω => m ω + c ω • R) (M.avg m + ε • R) ^ 2 ≤ 2 * ε * (pair (M.avg m) R - ∫ ω, pair (m ω) R ∂M.μ) := by
  have k := h.add ((BddFlags.const R).smul i)
  have q : 0 ≤ ε := e ▸ integral_nonneg p
  have a := pow_le_pow_left₀ (d2_nonneg ..) (M.d2_le k h) 2
  have j := (h.pair (.const R)).integrable (μ := M.μ)
  have b := (integral_mono (j.fun_add (i.integrable.mul_const (‖R‖ ^ 2))) (k.pair (.const R)).integrable fun ω => le_trans
    (by rw [pair_smul_left _ _ (p ω), pair_self]) (le_pair_add_left (m ω) (c ω • R) R)).trans (M.le_pair k n)
  rw [integral_add j (i.integrable.mul_const _)] at b
  simp only [d2_add_self, Flag.norm_smul _ (p _), integral_mul_const, e] at a b
  refine (d2_add_sq_le ..).trans ?_
  rw [Flag.norm_smul _ q, pair_smul_right _ _ q, pair_smul_right _ _ q]; nlinarith

theorem d2_add_sq (n : R.In (Neutral ·)) : d2 (M.avg (m · + R)) (M.avg m + M.μ.real univ • R) ^ 2 ≤
    2 * M.μ.real univ * (pair (M.avg m) R - ∫ ω, pair (m ω) R ∂M.μ) := by
  simpa using M.d2_add_smul_sq h n (.const 1) (by simp) rfl

theorem add_apart (n : R.In (Neutral ·)) (o : ∀ ω, (m ω).In (On S ·)) (o' : R.In (On Sᶜ ·)) : M.avg (m · + R) = M.avg m + M.μ.real univ • R := by
  simpa [(factors_on disjoint_compl_right).pair_eq (M.on_of h o) o', (factors_on disjoint_compl_right).pair_eq (o _) o', integral_mul_const, M.mean_eq h] using M.d2_add_sq h n

theorem gain_le_of_add (k : BddFlags m') (n : ∀ ω, (m ω).In (Neutral ·)) (r : R.In (Neutral ·)) (e : M.avg (m' · + R) = y + M.μ.real univ • R)
    (f : z.height ≠ ∞) : M.gain m z ≤ (‖y‖ + ∫ ω, d2 (m ω + R) (m' ω + R) ∂M.μ) * ‖z‖ := by
  have H := h.add (.const R)
  have K := k.add (.const R)
  have a := integral_mono ((M.integrable_resp h z).fun_add (integrable_const (pair R z))) (M.integrable_resp H z) fun ω => le_rampPairing_add_left _ _ z (n ω) r
  rw [integral_add (M.integrable_resp h z) (integrable_const _), integral_const, smul_eq_mul] at a
  have b := M.resp_four H K z 0
  have c := (M.isAverage K).le f
  have d := le_of_abs_le (abs_pair_sub_le (M.μ.real univ • R + y) (M.μ.real univ • R) z)
  rw [d2_add_self, pair_smul_left _ _ measureReal_nonneg, add_comm, ← e] at d
  simp only [gain, resp, rampPairing_zero_right, integral_zero, d2_zero] at b c ⊢; linarith

end

@[simp] theorem avg_zero : M.avg (fun _ => 0) = 0 := Flag.norm_eq_zero.1 (le_antisymm (by simpa using M.norm_le (.const 0)) (by simp))

theorem avg_const (n : R.In (Neutral ·)) : M.avg (fun _ => R) = M.μ.real univ • R := by simpa using M.d2_add_sq (.const 0) n

theorem resp_const_le (n : R.In (Neutral ·)) (f : z.height ≠ ∞) : M.resp (fun _ => R) z ≤ M.μ.real univ * pair R z + z.height.toReal / M.scale := by
  simpa [M.avg_const n, gain, pair_smul_left _ _ measureReal_nonneg] using (M.isAverage (.const R)).le f

variable (h : BddFlags m)
include h

theorem lawSupportedIn_avg {a b : ℝ} (l : ∀ᵐ ω ∂M.μ, (m ω).LawSupportedIn (Icc a b)) : (M.avg m).LawSupportedIn (Icc (M.μ.real univ * a) (M.μ.real univ * b)) := by
  have e (y : L.SubspaceFlag) (a b) : y.LawSupportedIn (Icc a b) ↔ excess 0 y (-a) ≤ 0 ∧ excess y 0 b ≤ 0 := by
    simp only [RampLaws.lawSupportedIn_Icc_iff₄, excess_nonpos_iff, Flag.le_def, shift_apply, const_apply, Flag.zero_apply, sub_nonpos]
    exact and_congr_left' ((Equiv.subRight a).forall_congr (by simp))
  have x := (M.excess_le (.const 0) h (.const (-a))).trans (integral_nonpos_of_ae (l.mono fun _ l => ((e ..).1 l).1))
  have y := (M.excess_le h (.const 0) (.const b)).trans (integral_nonpos_of_ae (l.mono fun _ l => ((e ..).1 l).2))
  exact (e ..).2 ⟨by simpa using x, by simpa using y⟩

theorem cost_youngFunctional_avg_le {φ κ} (k : BddFlags m') (y : IsYoung φ) (b : BddReal κ) (p : ∀ ω, 0 ≤ κ ω)
    (l : ∫ ω, κ ω ∂M.μ ≤ 1) : cost φ (M.avg fun ω => κ ω • m ω) (M.avg fun ω => κ ω • m' ω) ≤
      ∫⁻ ω, .ofReal (κ ω) * cost φ (m ω) (m' ω) ∂M.μ := by
  have key {m m' : Ω → L.SubspaceFlag} (j : BddFlags m) (k : BddFlags m') {φ} (y : IsYoung φ) :
      ∫⁻ c, .ofReal (excess (M.avg fun ω => κ ω • m ω) (M.avg fun ω => κ ω • m' ω) c) ∂y.upper ≤
        ∫⁻ ω, .ofReal (κ ω) * ∫⁻ c, .ofReal (excess (m ω) (m' ω) c) ∂y.upper ∂M.μ := by
    simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (p _)]
    rw [lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))]
    refine lintegral_mono_ae (y.ae_nonneg.mono fun c n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (BddReal.integrable (by fun_prop)) (.of_forall fun _ => mul_nonneg (p _) (by simp))]
    simp only [← excess_smul _ _ _ (p _)]
    exact ENNReal.ofReal_le_ofReal ((antitone_excess _ _ ((integral_mul_const ..).trans_le (mul_le_of_le_one_left n l))).trans
      (excess_le M ((j.smul b)) (k.smul b) (b.mul (.const c))))
  simp only [y.cost_meanDeviation_eq_lintegral_excess, mul_add]
  exact (add_le_add (key h k y) (key k h y.neg)).trans (le_lintegral_add ..)

theorem momentLE {B : ℝ} (l : ∀ ω, (m ω).MomentLE B) : (M.avg m).MomentLE (M.μ.real univ ^ 4 * B) := by
  have y : IsYoung (· ^ 4) := ⟨Even.convexOn_pow (by decide), by simp, fun _ => by positivity⟩
  have c := y.continuous.measurable
  rw [MomentLE, ← cost_differenceMean_zero _ c]
  obtain e | _ := eq_zero_or_neZero M.μ
  · simp [M.avg_congr (m := m) (m' := fun _ => 0) (by simp [e]), y.cost_diffMean_self]
  have q : 0 < M.μ.real univ := measureReal_univ_pos
  have a := M.cost_youngFunctional_avg_le (h.smul (.const (M.μ.real univ))) (.const 0) y (.const (M.μ.real univ)⁻¹) (by simp) (by simp [q.ne'])
  simp only [Flag.smul_smul _ (inv_pos.2 q).le q.le, inv_mul_cancel₀ q.ne', Flag.smul_zero, Flag.one_smul, avg_zero] at a
  refine a.trans ((lintegral_mono fun ω => mul_le_mul_right (?_ : _ ≤ .ofReal (M.μ.real univ ^ 4 * B)) _).trans ?_)
  · rw [← Flag.smul_zero (M.μ.real univ), cost_differenceMean_smul _ _ c q.le, cost_differenceMean_zero _ (by fun_prop)]
    simp only [mul_pow, ENNReal.ofReal_mul (y.nonneg _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (l ω) _
  · rw [lintegral_const, mul_right_comm, ← ofReal_measureReal, ← ENNReal.ofReal_mul (by simp), inv_mul_cancel₀ q.ne']; simp

private theorem flat_finite (c : IsFlatCone C) (k : ∀ ω, m ω ∈ C) (g : SimpleFunc Ω Ω) :
    M.avg (fun ω => m (g ω)) ∈ C ∧ ∀ x ∈ C, pair (M.avg fun ω => m (g ω)) x = ∫ ω, pair (m (g ω)) x ∂M.μ := by
  classical
  let f (A : Finset Ω) ω := if g ω ∈ A then m (g ω) else 0
  have b (A) : BddFlags (f A) := .ite (g.measurableSet_preimage A) (h.comp g.measurable) (.const 0)
  rw [show (fun ω => m (g ω)) = f g.range by simp only [f, g.mem_range_self, ite_true]]
  simp only [show ∀ ω, m (g ω) = f g.range ω by simp only [f, g.mem_range_self, ite_true, implies_true]]
  induction g.range using Finset.induction with
  | empty => simp [show M.avg (f ∅) = 0 from Flag.norm_eq_zero.1 (le_antisymm ((norm_le M ((b ∅))).trans (by simp [f])) (by simp)), c.zero]; simp [f]
  | insert a A n ih =>
    let κ := (g ⁻¹' {a}).indicator fun _ => (1 : ℝ)
    have i : BddReal κ := (BddReal.const 1).indicator (g.measurableSet_preimage _)
    have p : ∀ ω, 0 ≤ κ ω := indicator_nonneg (by simp)
    have q : 0 ≤ ∫ ω, κ ω ∂M.μ := integral_nonneg p
    have e (ω) : f (insert a A) ω = f A ω + κ ω • m a := by by_cases x : g ω = a <;> simp [f, κ, x, n]
    have j {x} (l : x ∈ C) : ∫ ω, pair (f (insert a A) ω) x ∂M.μ = pair (M.avg (f A)) x + (∫ ω, κ ω ∂M.μ) * pair (m a) x := by
      rw [ih.2 x l, ← integral_mul_const, ← integral_add ((b A).pair (.const x)).integrable (i.integrable.mul_const _)]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      simp only [e, c.pair_add l (show f A ω ∈ C from ite_mem.2 ⟨fun _ => k _, fun _ => c.zero⟩) (c.smul (p ω) (k a)), pair_smul_left _ _ (p ω)]
    suffices e : M.avg (f (insert a A)) = M.avg (f A) + (∫ ω, κ ω ∂M.μ) • m a from
      e ▸ ⟨c.add ih.1 (c.smul q (k a)), fun x l => by rw [j l, c.pair_add l ih.1 (c.smul q (k a)), pair_smul_left _ _ q]⟩
    have u := pow_le_pow_left₀ (d2_nonneg ..) (d2_le M ((b (insert a A))) (b A)) 2
    simp only [e, d2_add_self, Flag.norm_smul _ (p _), integral_mul_const] at u
    have l := mul_le_mul_of_nonneg_left ((j (k a)).ge.trans (le_pair M ((b _)) (c.neutral (k a)))) q
    refine d2_eq_zero.1 ((sq_nonpos_iff _).1 ((d2_add_sq_le ..).trans ?_))
    rw [pair_self] at l
    rw [Flag.norm_smul _ q, pair_smul_right _ _ q, pair_smul_right _ _ q]; linarith

theorem flat (c : IsFlatCone C) (k : ∀ ω, m ω ∈ C) (i : y ∈ C) (e : ∀ x ∈ C, pair y x = ∫ ω, pair (m ω) x ∂M.μ) : M.avg m = y := by
  obtain ⟨g, t⟩ := exists_samples h M.μ measurable_id'
  have b (n) := h.comp (g n).measurable
  have l : Converges _ _ _ := .of_le t (.of_forall fun n => d2_le M ((b n)) h)
  have u {x} (j : x ∈ C) : pair (M.avg m) x ≤ pair y x :=
    le_of_tendsto_of_tendsto' (l.pair (.const x)) (by simpa using (t.mul_const ‖x‖).const_add (pair y x)) fun n => by
      rw [(flat_finite M h c k _).2 x j, e x j, ← integral_mul_const, ← sub_le_iff_le_add',
        ← integral_sub ((b n).pair (.const x)).integrable (h.pair (.const x)).integrable]
      exact integral_mono (((b n).pair (.const x)).sub (h.pair (.const x))).integrable (((b n).d2 h).integrable.mul_const _)
        fun _ => le_of_abs_le (abs_pair_sub_le ..)
  have := le_of_tendsto_of_tendsto' ((Converges.const _).pair l) ((Converges.const y).pair l) fun n => u (flat_finite M h c k (g n)).1
  exact eq_of_le_pair (by simp only [← pair_self]; linarith [e y i, le_pair M h (c.neutral i), Flag.pair_comm y (M.avg m)])

theorem bessel {A : Type} [Fintype A] [DecidableEq A] {j : Ω → A} {ϱ} {x : A → L.SubspaceFlag} (n : ∀ ω, (m ω).In (Neutral ·)) (o : IsOrthogonalStaircase ϱ x)
    (u : ∀ a, MeasurableSet {ω | j ω = a}) (f : z.height ≠ ∞) :
    M.gain m z ≤ (√(∑ a, M.μ.real {ω | j ω = a} ^ 2) + ∫ ω, d2 (m ω + ϱ) (x (j ω) + ϱ) ∂M.μ) * ‖z‖ := by
  let : MeasurableSpace A := ⊤
  have J : Measurable j := measurable_to_countable' u
  obtain ⟨C, c, r, Y⟩ := o.flat
  obtain ⟨y, X, e⟩ := c.exists_sum Y (a := fun a => M.μ.real {ω | j ω = a}) (by simp) .univ
  have b := (BddFlags.of_finite x).comp J
  refine (M.gain_le_of_add (y := y) h b n (c.neutral r) (M.flat (b.add (.const ϱ)) c (fun _ => c.add (Y _) r) (c.add X (c.smul (by simp) r)) fun v l => ?_) f).trans
    (mul_le_mul_of_nonneg_right (add_le_add (Real.le_sqrt_of_sq_le ?_) le_rfl) (by simp))
  · simp only [c.pair_add l (Y _) r]
    rw [c.pair_add l X (c.smul (by simp) r), pair_smul_left _ _ (by simp), integral_add (b.pair (.const v)).integrable (integrable_const _), e v l,
      ← integral_map (f := fun a => pair (x a) v) J.aemeasurable .of_discrete, integral_fintype .of_finite]
    simp [map_measureReal_apply J, preimage]
  · rw [← pair_self, e y X]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Flag.pair_comm, e _ (Y i), Fintype.sum_eq_single i fun _ n => by simp [o.pair_eq n], pair_self, ← mul_assoc, ← sq]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by simp) (o.norm_le i))

end FiniteCoverTheory.MarkedPlaceFamily
