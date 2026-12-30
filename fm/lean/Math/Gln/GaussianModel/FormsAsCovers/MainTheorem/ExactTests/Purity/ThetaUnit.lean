import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.UnitSlope
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Base.Main

noncomputable section
namespace FormsAsCovers.Summit.Exact.Theta
open Real Set MeasureTheory NumberField Grand Grand.𝔸 FormsAsCovers.Infinity FormsAsCovers.Infinity.Patch FormsAsCovers.Infinity.Pole
open Matrix hiding vec exp_neg
open FormsAsCovers.Tube (view)
open FormsAsCovers.Graph (IsGauss RankOne Pair)
open FormsAsCovers.Graph.GraphBandOrders (acting quarter squareFrame profile)
open scoped SchwartzMap
variable {n : ℕ}

theorem smear_norm (f v) (p : ℂ) : Pole.smear f v (‖p‖ : ℝ) = Pole.smear f v p := by
  let u := Circle.exp p.arg
  rw [Pole.smear, ← (rotation u).measurePreserving.integral_comp (rotation u).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  simp only [(rotation u).norm_map]; congr 3
  have e : (‖p‖ : ℂ) * u = p := Complex.norm_mul_exp_arg_mul_I _
  rw [rotation_apply]; linear_combination ζ * e

theorem hasTotal_heap {K : Complexify n 1} {F : 𝓢(Euc (Fin n), ℝ)} {f} (hF : ∀ v, F v = f (K.e v 0)) (cont : Continuous f) (round : ∀ u v, ‖u‖ = ‖v‖ → f u = f v) (at0 : f 0 = 0)
    (zero : ∫ v, F v = 0) {c : Chain n} {b : BlurredBall n n} {x} (hb : c.IsSmoothedChain b) (h : Represents K b.toBallForms x) (ne : x.1 0 0 ≠ 0) :
    Entry.HasTotal (heap (fun v => f (‖x.1 0 0‖ • v)) (log (‖x.1 0 0‖ / ‖x.2.1 0 * x.2.2 0‖))) 0 (c.G (Test.cell F 0 1) / c.z) := by
  have z := hb.z_pos; have pρ := (length_eq hb h).1
  have pp : x.2.1 0 ≠ 0 := left_ne_zero_of_mul (norm_pos_iff.1 pρ)
  have T := (Entry.hasTotal_mass c 1 (φ := Test.cell F 0 1) (by simp [Test.integral_cell, zero])).congr (a' := 0) (T' := c.G (Test.cell F 0 1))
    (fun _ => rfl) (by simp [Test.cell_apply, hF, at0]) (by simp [hb.tailPart_eq_zero])
  refine (T.comp (inv_pos.2 z) (log (‖x.2.1 0‖ / ‖x.1 0 0‖))).congr (fun τ => ?_) rfl (by ring)
  generalize er : (τ - _) / c.z⁻¹ = r
  replace er : exp (r / c.z) = exp τ / (‖x.2.1 0‖ / ‖x.1 0 0‖) := by rw [← er, div_inv_eq_mul, mul_div_cancel_right₀ _ z.ne', exp_sub, exp_log (by positivity)]
  rw [c.mass_apply, hb.measure_eq]
  refine ((Boundary.Leaf.hasSum_cell (b := b.flow (r / c.z)) (h.flow (r / c.z)) cont hF).congr_fun fun t => congrArg₂ (Pole.bell · * ·) ?_ ?_).tsum_eq.symm
  · simp only [rescale, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, norm_eq_abs, abs_exp] at pρ ⊢
    rw [Real.exp_neg, Real.exp_neg, exp_log (by positivity), er]; field_simp
  refine .trans (b := Pole.smear f (x.1 0 0 * t 0) (exp (r / c.z) * x.2.1 0)) ?_ rfl
  rw [show exp τ = ‖exp (r / c.z) * x.2.1 0 / x.1 0 0‖ by rw [norm_div, norm_mul, Complex.norm_of_nonneg (exp_nonneg _), er]; field_simp, smear_norm]
  exact integral_congr_ae (.of_forall fun ζ => congrArg (_ * ·) (round _ _ (by rw [norm_smul, norm_norm, ← norm_mul]; congr 1; field_simp)))

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]

theorem exists_heap [RankOne n] (two : n = 2) : ∃ (K : Complexify n 1) (f : 𝓢(ℂ, ℝ)), f 0 = 0 ∧ ∫ v, f v = 0 ∧ (∀ r, ∑' t : Atom 1, f (exp r • t 0) = profile n (-2 * r)) ∧
    ∀ c, IsQuaternion c → ∃ κ x, Polar.HasLabel K (view c 1) κ x ∧
      (x.1 0 0 ≠ 0 → Entry.HasTotal (heap (fun v => f (‖x.1 0 0‖ • v)) (log (‖x.1 0 0‖ / ‖x.2.1 0 * x.2.2 0‖))) 0 (c.val (Graph.thetaUnit n 0) / c.z)) := by
  obtain ⟨R, det, ⟨i, hi, comm⟩, frame⟩ : ∃ R : GL (Fin n) ℝ, |R.1.det| = 1 ∧ (∃ i, i * i = -1 ∧ (acting n i).map Int.cast * R.1 = R.1 * quarter n) ∧
      squareFrame n = ratGL (Tube.coords n).mat * Chain.join R 1 :=
    have h := (Graph.GraphBandOrders.exists_square n).choose_spec; ⟨_, h.1, h.2.2 two, by rw [squareFrame]⟩
  obtain ⟨K, rot⟩ := Boundary.Leaf.exists_acting (k := 1) hi two
  obtain ⟨e, conf, turn⟩ := exists_isometry K det (by rwa [Complexify.J, rot])
  have : NeZero n := ⟨by omega⟩
  obtain ⟨F, seed, zero, unit⟩ : ∃ F : 𝓢(Euc (Fin n), ℝ), ⇑F = Graph.GraphBandOrders.seed ∧ ∫ v, F v = 0 ∧ ∀ c : Chain n, c.val (Graph.thetaUnit n 0) = c.G (squareFrame n • Test.cell F 0 1) :=
    have p : Graph.GraphBandOrders.IsPair (Graph.seedMap n) (Graph.seedMap n) := by simpa using Graph.GraphBandOrders.isPair_seed
    ⟨Graph.GraphBandOrders.moved (Graph.seedMap n) 0 (.refl ..), by ext; simp; rfl, (p.moved 0 _).integral_eq.trans (by simp), fun _ => rfl⟩
  have at0 : F 0 = 0 := by simp [seed]
  obtain ⟨a', b'⟩ : (Chain.join R 1 • Test.cell F 0 1) 0 = 0 ∧ ∫ x, (Chain.join R 1 • Test.cell F 0 1) x = 0 :=
    let φ := Chain.join R 1 • (⟨Test.cell F 0 1, by simpa, by simpa [Test.integral_cell]⟩ : Exponent n); ⟨φ.2, φ.3⟩
  obtain ⟨F', val, same⟩ : ∃ F' : 𝓢(Euc (Fin n), ℝ), (∀ v, F' v = F (e (K.e v 0))) ∧ Chain.join R 1 • Test.cell F 0 1 = Test.cell F' 0 1 := by
    have (x : Fin n → 𝔸) : finite ((Chain.join R 1)⁻¹.1.mulVec x) = finite x := by
      rw [finite_mulVec]; change (finiteGL (Chain.join R 1)⁻¹).1.mulVec _ = _
      rw [map_inv, show finiteGL (Chain.join R 1) = 1 from map_one (Matrix.GeneralLinearGroup.map (n := Fin n) Zhat.subtype)]; simp
    refine ⟨(Chain.join R 1 • Test.cell F 0 1).slice 0, fun v => ?_, ?_⟩
    · simp only [Test.cell_apply _ _ (one_ne_zero' ℚ), Test.slice_apply, Test.act_apply, real_mulVec]
      rw [this, ← conf, real_vec]; exact ite_eq_left (by simp)
    ext x
    simp only [Test.cell_apply _ _ (one_ne_zero' ℚ), Test.slice_apply, Test.act_apply, real_mulVec]
    rw [this, this]; simp
  refine ⟨K, SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e.toContinuousLinearEquiv F, by simpa, (e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding F).trans zero,
    fun r => ?_, fun c ⟨fixed, b, hb⟩ => ?_⟩
  · obtain ⟨O, sum⟩ := turn (exp r : ℝ)
    rw [← Graph.GraphBandOrders.theta_seed O, ← seed, sum _ (by rw [Complex.norm_of_nonneg (exp_nonneg r), ← exp_nat_mul]; simp)]; simp
  obtain ⟨b, hb, -⟩ := Chain.Motion.exists_isBlurred hb (1 * ratGL (Tube.coords n).mat)⁻¹
  obtain ⟨b, x, hb, h⟩ := (Boundary.Leaf.isComplex_view hi rot fixed
    ⟨fun _ b _ => b.q.rank_le_width.trans (b.rank_le.trans two.le), fun _ _ => (Matrix.rank_le_width _).trans two.le⟩ (one_mem _)).exists_point hb
  refine ⟨_, x, ⟨b, hb, rfl, h⟩, fun ne => (hasTotal_heap (f := fun v => F (e v)) val (by fun_prop) (fun u v eq => by simp only [seed, Graph.GraphBandOrders.seed, Graph.GraphBandOrders.gauss, norm_smul, e.norm_map, eq])
    (by simpa) (by rw [same] at b'; simpa [Test.integral_cell] using b') hb h ne).congr (fun _ => rfl) rfl ?_⟩
  rw [Tube.view_z, unit, ← same, view, Chain.smul_G, a', b', frame, ← mul_smul]; simp

def theta (p : Pair n) : ℝ := p.det.val (Graph.thetaUnit (Graph.base n) 0)

variable [NeZero n] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2)
include hi two

theorem exists_pole_le : ∃ C ≥ 0, ∀ p : Pair n, (p.chain.z = 0 ↔ p.chain.mirror.z = 0) → (IsQuaternion p.det → p.det.mirror.z ≤ 3 / 2 * p.det.z) → -theta p ≤ C * p.chain.z := by
  obtain ⟨A, pA, order⟩ := exists_isOrder_theta (n := Graph.base n) two
  refine ⟨A * (5 / 2), by positivity, fun p legs le => ?_⟩
  replace order := order 0 _ p.det_fixed
  simp only [sub_zero, abs_zero, mul_zero, Real.exp_zero, mul_one] at order
  have pos σ := (Graph.GraphBandOrders.profile_pos (d := Graph.base n) two.le σ).le
  obtain z | z := p.chain.z_nonneg.eq_or_lt'
  · simpa [z] using! (order.1 ⟨(legs_det p).1.trans z, (legs_det p).2.trans (legs.1 z)⟩).nonneg fun σ => mul_nonneg (Graph.graph_nonneg ..) (pos σ)
  have q := (isQuaternion_det hi two z (p.chain.mirror.z_nonneg.lt_of_ne' (legs.not.1 z.ne'))).1
  rw [← (legs_det p).1, theta]
  linarith [(abs_le.1 (order.2 q)).1, mul_nonneg (depth_nonneg p.det) (pos (spot p.det)), mul_le_mul_of_nonneg_left (le q) pA]

omit hi two in
structure IsSteep {P : Type} (At : P → ℝ → ℝ → Prop) (w : P → ℝ) (C : ℝ) : Prop where
  size {p r a} : At p r a → |r| ≤ 2 → C ≤ a → w p ∈ Icc 0 (C * a)
  close {p q r s a b} : At p r a → At q s b → |r| ≤ 2 → |s| ≤ 2 → C ≤ a → C ≤ b → |b - a| ≤ 2⁻¹ → |b - a| ≤ C * (|w q - w p| + |s - r| * exp (max a b / 2))

theorem eventually_isSteep {k ε} (K : Complexify n k) (pε : 0 < ε) : ∀ᶠ C in Filter.atTop, IsSteep
    (fun p r a => p ∈ good n ε ∧ ∃ κ x, Polar.HasLabel K (view p.chain 1) κ x ∧ ‖detAt x‖ = exp r ∧ ‖yAt x‖ = exp (-a)) (fun p => theta p / p.chain.z) C := by
  obtain ⟨⟨K', f, zero, mean, sum, heap⟩, A, pA, order⟩ := And.intro (exists_heap (n := Graph.base n) two) (exists_isOrder_theta (n := Graph.base n) two)
  have cont : ContinuousOn (fun r => profile (Graph.base n) (-2 * r)) (Icc (-2) 2) := ((Graph.GraphBandOrders.decays_profile _ 0).choose_spec.continuous.comp (by fun_prop)).continuousOn
  obtain ⟨⟨c, pc, low⟩, B, top⟩ := And.intro (isCompact_Icc.exists_forall_le' cont fun _ _ => Graph.GraphBandOrders.profile_pos two.le _) (isCompact_Icc.exists_bound_of_continuousOn cont)
  filter_upwards [exists_lipschitz f zero mean pc fun r m => sum r ▸ low r (abs_le.1 m), Filter.eventually_ge_atTop (B + c), Filter.eventually_forall_ge_atTop.2
    ((tendsto_exp_neg_atTop_nhds_zero.eventually_le_const pε).and (Filter.eventually_ge_atTop (A * 82 / c)))] with C close big deep
  have key {p : Pair n} {r a} (h : p ∈ good n ε ∧ ∃ κ x, Polar.HasLabel K (view p.chain 1) κ x ∧ ‖detAt x‖ = exp r ∧ ‖yAt x‖ = exp (-a)) (near : |r| ≤ 2) (le : C ≤ a) :
      Entry.HasTotal (Theta.heap (fun v => f (exp r • v)) a) 0 (theta p / p.chain.z) ∧ theta p / p.chain.z ∈ Icc 0 (C * a) := by
    obtain ⟨⟨good, κ, x, has, er, ea⟩, small, far⟩ := And.intro h (deep a le)
    have ne : detAt x ≠ 0 := norm_pos_iff.1 (er ▸ exp_pos r); have pa : 0 ≤ a := far.trans' (by positivity); have z := (True.Base.legs_pos has).1
    obtain ⟨q, ed, es⟩ := True.Base.depth_label hi two good has ne (ea ▸ small) (by simpa [ea])
    obtain ⟨_, y, label, total⟩ := heap _ q
    obtain ⟨e₁, e₂, -, len⟩ := True.Base.moduli good has ne (ea ▸ small) label
    replace total := total (by rwa [← norm_ne_zero_iff, e₁, norm_ne_zero_iff])
    rw [e₁, e₂, norm_mul, er, ea, div_mul_cancel_left₀ (exp_ne_zero r), ← Real.exp_neg, neg_neg, log_exp, (legs_det p).1] at total
    rw [ea, exp_eq_exp, neg_inj, (legs_det p).1, eq_div_iff z.ne'] at ed
    have mirror : p.chain.mirror.z ≤ 81 * p.chain.z := by
      have := p.chain.mirror.z_nonneg
      grw [← len, er, ← show 9⁻¹ ≤ exp r from inv_le_of_inv_le₀ (exp_pos r) (Real.exp_neg r ▸ exp_le_nine ((neg_le_abs r).trans near)), ← sq_nonneg ‖yAt x‖]; linarith
    have pole := (order 0 _ p.det_fixed).2 q
    simp only [sub_zero, abs_zero, mul_zero, Real.exp_zero, mul_one, legs_det, ← ed, es, er, log_exp] at pole
    replace pole := abs_le.1 (pole.trans (show _ ≤ a * p.chain.z * c by grw [mirror, ← far]; apply le_of_eq; field_simp; norm_num))
    refine ⟨total, div_nonneg ?_ z.le, (div_le_iff₀ z).2 ?_⟩ <;> rw [theta]
    · linarith [mul_le_mul_of_nonneg_left (low r (abs_le.1 near)) (mul_nonneg pa z.le)]
    grw [← big, ← le_of_abs_le (top r (abs_le.1 near))]; linarith
  exact ⟨(key · · · |>.2), fun x y r s a b near => close r s a b near (key x r a).1 (key y s b).1⟩

end FormsAsCovers.Summit.Exact.Theta
