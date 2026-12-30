import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.CountableTestFamilies
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Horoball.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Topology Main Fibres Summit.Boundary Layers Joint
open Real (exp exp_pos)
open Layers.Family (singleCutConstant one_le_singleCutConstant)
open Grand (frank)
open Grand.Limit (Divisors IsConvex majorant)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {w : FactorWithLines C.pr C.total X} {s : ℝ}

theorem chainWeight_zero {n} [NeZero n] (c : Grand.Chain n) : c.zp 0 = 0 := by simp [Grand.Chain.zp, Grand.Chain.anomaly, Grand.Chain.shrink]

open NumberField in
theorem eventually_slow (s : ℝ) (m : ℕ) :
    ∀ᶠ K : ℝ in atTop, ∀ q, min (placeClassProfile w s q) ((C.pr (w.σ q)).det.mirror.zp m) ≤ K * (C.pr (w.σ q)).det.zp m := by
  obtain rfl | m0 := eq_or_ne m 0
  · simp [chainWeight_zero]
  have strip := Near.isStrip_place G.bases.hi G.bases.two C.family C.classes.outer C.classes.good (-s)
  obtain ⟨A, A0, le⟩ := Period.Plain.exists_bandOrder_le (m := Graph.base G.n) (ψ := fun t => C.classes.ψ (t - -s) / 8)
    ((C.classes.bell.smooth.continuous.comp (continuous_sub_right _)).div_const 8) ((C.classes.bell.compact.comp_homeomorph (.subRight (-s))).comp_left (g := (· / 8)) (zero_div _))
  filter_upwards [eventually_ge_atTop (exp (1 - s)), (FinitePlace.hasFiniteMulSupport (K := Grand.Fld G.n) (Nat.cast_ne_zero.2 m0)).preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
    |>.eventually_all.2 fun v _ => eventually_ge_atTop (A * Graph.step v / -Real.log (FinitePlace.mk v (m : Grand.Fld G.n)))] with K large all q
  have K0 := (exp_pos _).trans_le large
  obtain neg | pos := le_or_gt (min (placeClassProfile w s q) ((C.pr (w.σ q)).det.mirror.zp m)) 0
  · exact neg.trans (mul_nonneg K0.le (le_max_right ..))
  obtain ⟨inside, pos⟩ := lt_min_iff.1 pos
  have slow : (C.pr (w.σ q)).det.mirror.z = 0 := (Grand.Chain.z_nonneg _).eq_or_lt'.resolve_right fun l => pos.ne' (Grand.Chain.zp_eq_zero_of_z_pos _ l m)
  have fast : (C.pr (w.σ q)).det.z = 0 := (Infinity.Pole.legs_det _).1.trans <| Exact.scale_z.symm.trans <| (C.classes.outer.legs (foot w s q) inside).2 <|
    (Infinity.Pole.legs_det _).2.symm.trans ((Near.scale_mirror (C.pr (w.σ q))).trans (mul_eq_zero_of_right _ slow))
  have under : placeClassProfile w s q ≤ _ := strip.le (p := w.σ q) ⟨fast, slow⟩
  have fixed := (C.pr (w.σ q)).det_fixed
  generalize (C.pr (w.σ q)).det = c at *
  have second := Graph.Horoball.primeOrder_eq_neg_mul_log fixed.isFixed_fieldMirror (by simpa using slow) m0
  rw [show c.fieldMirror.zp m = c.mirror.zp m by simp] at second
  generalize c.fieldMirror.prime = v at second
  have neg : Real.log (FinitePlace.mk v (m : Grand.Fld (Graph.base G.n))) < 0 := neg_of_mul_neg_right (neg_pos.1 (second ▸ pos)) (Grand.Chain.zFin_nonneg ..)
  replace all : A * Graph.step v ≤ K * -Real.log (FinitePlace.mk v (m : Grand.Fld (Graph.base G.n))) :=
    (div_le_iff₀ (neg_pos.2 neg)).1 (all v fun e => neg.ne ((congrArg Real.log e).trans Real.log_one))
  have first : -(c.zFin v * Real.log (FinitePlace.mk v (m : Grand.Fld (Graph.base G.n)))) ≤ c.zp m := by
    obtain rfl | ne := eq_or_ne v c.prime
    exacts [(Graph.Horoball.primeOrder_eq_neg_mul_log fixed fast m0).ge, by simp [Grand.Chain.zFin, ne, Grand.Chain.zp]]
  have z := c.zFin_nonneg v; have step := Graph.GraphBandOrders.step_pos (v := v)
  grw [← first, second]
  obtain l | l := le_or_gt (c.fieldMirror.zFin v) (K * c.zFin v)
  · exact min_le_of_right_le (by nlinarith only [l, neg])
  refine min_le_of_left_le (under.trans ((le c fixed _ (mul_nonneg z step.le) fun σ ne => ?_).trans (by nlinarith only [all, z])))
  by_contra! big
  have e := (Graph.GraphBandOrders.graph_mass fixed ((mul_nonneg z step.le).trans_lt big).ne' v).2 (min_lt_of_left_lt big)
  rw [← mul_assoc, mul_left_inj' step.ne', Real.exp_neg, inv_mul_eq_iff_eq_mul₀ (exp_pos _).ne'] at e
  exact l.not_ge (e.trans_le (mul_le_mul_of_nonneg_right (le_trans (Real.exp_le_exp.2
    (by linarith [le_of_abs_le (C.classes.bell.near (div_ne_zero_iff.1 ne).1), C.classes.small.2])) large) z))

theorem slow_le {q} (pos : 0 < placeClassProfile w s q) : C.slow (w.σ q) ≤ 2 * exp (-s) * C.fast (w.σ q) := by
  suffices (Exact.scale (-s) (C.pr (w.σ q))).det.mirror.z ≤ 2 * (Exact.scale (-s) (C.pr (w.σ q))).det.z by
    rw [Near.scale_mirror, show (Exact.scale (-s) (C.pr (w.σ q))).det.z = C.fast (w.σ q) from Grand.Chain.smul_z .., Real.exp_neg, inv_mul_le_iff₀ (exp_pos _)] at this
    exact this.trans_eq (by ring)
  obtain fin | inf := Five.legs C.classes (foot w s q) pos
  · exact fin.2.trans_le (mul_nonneg zero_le_two (Grand.Chain.z_nonneg _))
  exact Infinity.True.Base.mirror_le inf ((C.classes.bell.near (right_ne_zero_of_mul ((add_pos_of_pos_of_nonneg (mul_pos four_pos (mul_pos two_pos pos))
    (mul_nonneg (add_nonneg C.tube_family.nonneg zero_le_four) (Grand.Chain.z_nonneg _))).trans_le (C.classes.outer.strict.pole.choose_spec.2 (foot w s q) inf).1).ne')).trans (by linarith [C.classes.small.2]))

theorem inf_add_le (x a b : ℝ) : max (min x (a + b)) 0 ≤ 1 * max (max (min x a) 0 + max (min x b) 0) 0 := by grind

set_option maxHeartbeats 600000 in
theorem on_fibres {F : Family X} {t D W a M} (small : F.Small D) (mW : W ∈ F.base) (le : W ≤ placeClassProfile w s) (mz : C.fast ∘ w.σ ∈ F.base) (mF : fibres w M ∈ F.base)
    (mem : ∀ m, (fun q => (C.pr (w.σ q)).det.zp m) ∈ F.base) (a0 : 0 < a) (null : ∀ p : ℕ, p.Prime → ∀ ε > 0, F.HasDeepNormOnLayer t D (W ⊓ fun q => (C.pr (w.σ q)).det.zp p) ε)
    (on : F.HasDeepNormOnLayer t D (W ⊓ C.fast ∘ w.σ) a) : F.HasDeepNormOnLayer t D (W ⊓ fibres w M) (singleCutConstant d * a) := by
  have fee : 0 < 2 * price d ^ 3 := by have := price_one_le_frameConstant d; positivity
  let N : AddSubmonoid (P → ℝ) := ⟨⟨{U | U ∈ F.base ∧ ∀ ε > 0, F.HasDeepNormOnLayer t D (W ⊓ U) ε}, fun a b => ⟨add_mem a.1 b.1, fun ε p =>
    (small.on (small.union (a.2 _ (div_pos p fee)) (b.2 _ (div_pos p fee)) (div_pos p fee).le (F.inf_mem mW a.1) (F.inf_mem mW b.1)) (F.inf_mem mW (add_mem a.1 b.1)) 1
      fun _ => inf_add_le ..).mono (mul_div_cancel₀ _ fee.ne').le⟩⟩,
    zero_mem _, fun ε p => (small.on Family.on_zero (F.inf_mem mW (zero_mem _)) 0 (by simp)).mono p.le⟩
  have each (m : ℕ) : (fun q => (C.pr (w.σ q)).det.zp m) ∈ N := by
    induction m using Nat.recOnMul with
    | zero => exact Set.mem_of_eq_of_mem (funext fun _ => chainWeight_zero _) N.zero_mem
    | one => exact Set.mem_of_eq_of_mem (funext fun q => Grand.Chain.fibreWeight_eq_zero _ (Grand.Chain.leg_prime _).not_dvd_one) N.zero_mem
    | prime p h => exact ⟨mem p, null p h⟩
    | mul a b x y =>
      obtain z | z := eq_or_ne (a * b) 0
      · exact z ▸ Set.mem_of_eq_of_mem (funext fun _ => chainWeight_zero _) N.zero_mem
      refine Set.mem_of_eq_of_mem (funext fun q => ?_) (N.add_mem x y)
      exact (C.pr (w.σ q)).det.z_nonneg.eq_or_lt'.elim (FormsAsCovers.Tube.zParameter_mul · z) fun l => by simp [Grand.Chain.zp_eq_zero_of_z_pos _ l]
  have all := N.sum_mem fun m (k : m ∈ M) => each m
  obtain ⟨K, large, slow⟩ := ((eventually_ge_atTop (2 * exp (-s))).and (M.eventually_all.2 fun m k => eventually_slow (w := w) s m)).exists
  have K0 : 0 ≤ K := le_trans (by positivity) large
  refine small.on (small.union on (all.2 a a0) a0.le (F.inf_mem mW mz) (F.inf_mem mW all.1)) (F.inf_mem mW mF) (1 + K) fun q => ?_
  simp only [posPart_def, Pi.smul_apply, Pi.add_apply, Pi.sup_apply, Pi.inf_apply, Pi.zero_apply, Finset.sum_apply, smul_eq_mul, Function.comp_apply]
  obtain neg | pos := le_or_gt (W q) 0
  · exact (max_le (min_le_of_left_le neg) le_rfl).trans (by positivity)
  have nonneg (m) (_ : m ∈ M) : 0 ≤ (C.pr (w.σ q)).det.zp m := le_max_right ..
  have x : 0 ≤ C.fast (w.σ q) := Grand.Chain.z_nonneg _
  have y := Finset.sum_nonneg nonneg
  have key : min (W q) (fibres w M q) ≤ (1 + K) * (C.fast (w.σ q) + ∑ m ∈ M, (C.pr (w.σ q)).det.zp m) := by
    by_cases! h : ∀ m ∈ M, (C.pr (w.σ q)).det.mirror.zp m ≤ K * (C.pr (w.σ q)).det.zp m
    · have a := (slow_le (pos.trans_le (le q))).trans (mul_le_mul_of_nonneg_right large x)
      exact min_le_of_right_le (by simp only [fibres, Finset.sum_add_distrib]; linarith [(Finset.sum_le_sum h).trans (Finset.mul_sum ..).ge])
    obtain ⟨m, k, h⟩ := h
    exact min_le_of_left_le ((le q).trans (((min_le_iff.1 (slow m k q)).resolve_right h.not_ge).trans (mul_le_mul (by linarith) (by linarith [Finset.single_le_sum nonneg k]) (nonneg m k) (by linarith))))
  refine max_le ((le_min ((min_le_left ..).trans (le_mul_of_one_le_left pos.le (le_add_of_nonneg_right K0))) key).trans ?_) (by positivity)
  rw [← mul_min_of_nonneg _ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left ((le_max_left ..).trans ((inf_add_le ..).trans_eq (one_mul _))) (by positivity)

end FormsAsCovers.Summit.Far.Short
