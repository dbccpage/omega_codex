import Gln.GaussianModel.FiniteCovers.Shadows.StageProbes.SubspaceValues
import Gln.GaussianModel.FiniteCovers.Shadows.StageProbes.RegularDivisors
import Gln.GaussianModel.Foundations.Motives.Reductions.Curve
import Gln.GaussianModel.Foundations.Motives.Reductions.Tower
import Gln.GaussianModel.Foundations.Integers.Main
import Mathlib.Analysis.Convex.PartitionOfUnity

noncomputable section
namespace FiniteCoverTheory.Shadows.Low
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.SlidingFunctions MeasureTheory Set Filter Topology Metric
open GaussianFoundations.Rules (IsOpenProfile mass comass)
open GaussianFoundations.Motives (Onto)
open scoped ENNReal
variable {L L₁ L' : Lin} [World L] [Sheaves L] [Places L] [World L₁] [World L'] [Sheaves L'] [Places L'] {Z Z' : Flow} {B η : ℝ} {φ α : Z' → ℝ}

structure Margin (C : (Z' → ℝ) → ℝ≥0∞) (φ α : Z' → ℝ) (η : ℝ) : Prop where
  isOpen : IsOpenProfile α
  finite : C α ≠ ∞
  pos : 0 < mass α
  crosses {z y : Z'} {t : ℝ} : 0 < α z → 0 < t → t + η < φ y → α z + t / Z'.exp z ≤ φ (z * y)
  massMulComassAddLe : mass φ * comass α + (C α).toReal ≤ mass α * (mass φ + η)

theorem isOpenProfile_of (c : Continuous φ) (n : ∀ z, 0 ≤ φ z) (k : HasCompactSupport φ) : IsOpenProfile φ :=
  ⟨n, c.lowerSemicontinuous, (k.isCompact_range c).bddAbove, k⟩

theorem exists_margin {D : PrimeDivisors L Nat.Primes} (C : Motives.Curve D Z') (o : IsOpenProfile φ) (c : Continuous φ) (p : 0 < η) :
    ∃ α, Margin C.energy φ α η := by
  obtain ⟨δ, d, uniform⟩ := Metric.uniformContinuous_iff.1 (o.compact.uniformContinuous_of_continuous c) (η / 3) (by positivity)
  obtain ⟨M, bound⟩ := o.bdd
  have small : ∀ᶠ z : Z' in 𝓝 1, dist z 1 < δ ∧ M * |Z'.exp z⁻¹ - 1| < η / 3 ∧ mass φ * Z'.exp z < mass φ + η / 2 := by
    refine .and ?_ (.and ?_ ?_) <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  obtain ⟨r, r0, small⟩ := nhds_basis_closedBall.eventually_iff.1 small
  obtain ⟨A, a, co, fin, near⟩ := C.exists_smooth (φ := fun z => max (r - dist z 1) 0) (isOpenProfile_of (by fun_prop) (fun _ => le_max_right ..)
    (.intro (isCompact_closedBall 1 r) fun z h => by simp_all [le_of_lt])) (by fun_prop) (half_pos r0)
  have supp {z} (h : 0 < A z) := @small z (le_of_lt (by simpa using h.trans_le (near z).2))
  have pos : 0 < mass A := Rules.mass_pos a.profile co ((near 1).1.trans_lt' (by simp [r0]))
  obtain ⟨K, high⟩ := a.bdd
  have e : ∀ᶠ t : ℝ in 𝓝 0, t * K < η / 3 ∧ t * (C.energy A).toReal < mass A * (η / 2) := by
    refine .and ?_ ?_ <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [p, pos])
  obtain ⟨t, ⟨thin, cheap⟩, t0 : 0 < t⟩ := ((e.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and eventually_mem_nhdsWithin).exists
  refine ⟨t • A, a.smul t0.le, by rw [C.energy_const_smul a t0]; finiteness, by simp [t0, pos], fun {z y s} x s0 l => ?_, ?_⟩
  · obtain ⟨u, v, -⟩ := supp ((mul_pos_iff_of_pos_left t0).1 x)
    have h1 := (abs_lt.1 (@uniform (z * y) (1 * y) (by rwa [dist_mul_right]))).1
    have h2 : s * (Z'.exp z⁻¹ - 1) ≤ M * |Z'.exp z⁻¹ - 1| := by grw [le_abs_self (_ - _)]; gcongr; linarith [bound (mem_range_self y)]
    have h3 := mul_le_mul_of_nonneg_left (high (mem_range_self z)) t0.le
    rw [one_mul] at h1; rw [Z'.exp_inv] at h2 v
    rw [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]; linarith
  · have : mass φ * comass A ≤ (mass φ + η / 2) * mass A := by
      rw [comass, ← integral_const_mul, mass.eq_1 A, ← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (integral_nonneg o.nonneg) (mul_nonneg (Z'.exp_pos z).le (a.nonneg z)))
        (a.profile.integrable.const_mul _) (.of_forall fun z => ?_)
      obtain n | n := (a.nonneg z).eq_or_lt
      · simp [← n]
      · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (supp n).2.2.le (a.nonneg z)
    rw [Rules.comass_smul, Rules.mass_smul, C.energy_const_smul a t0, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg t)]; nlinarith

variable {S : Stage L Z} {𝒰 : Ultrafilter ℕ} {Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L₁} {ξ : ℕ → ℝ} {Q : Parts L₁ Z B} {δ : Ext L L₁}

theorem exists_lie_near (S : Stage L Z) {g : Z → ℝ} (u : UniformContinuous g) (p : 0 < η) :
    ∃ (Z' : Flow) (q : Onto Z Z') (φ : C(Z', ℝ)), Z'.Lie ∧ ∀ z, |φ (q z) - g z| ≤ η := by
  have := S.ground.large
  obtain ⟨r, r0, near⟩ := Metric.uniformContinuous_iff.1 u η p
  obtain ⟨X, m, -, inj, -⟩ := S.E.exists_generator
  obtain ⟨ε, e, far⟩ := (Z.isCompact_ker.diff (isOpen_ball (x := 1) (ε := r / 2))).exists_forall_le' (a := 0)
    ((S.E.act.continuous m).dist (continuous_const (y := S.E.act 1 X))).continuousOn fun z h => dist_pos.2 fun k => h.2 (by simp [inj k, r0])
  obtain ⟨Z', q, Y, lie, y, d, fix⟩ := (curves S).exists_lie m (half_pos e)
  have ker {u} (h : q u = 1) : dist u 1 < r / 2 := not_not.1 fun n => by
    have a := far u ⟨(q.pos_hom u).symm.trans ((congrArg _ h).trans Z'.pos_one), n⟩
    have b := (S.E.act u).dist_eq m y
    rw [S.E.act.one_apply m] at a; rw [fix u h] at b
    linarith [dist_triangle_right (S.E.act u X) X Y]
  obtain ⟨φ, h⟩ := exists_continuous_forall_mem_convex_of_local_const (t := fun y => ⋂ (z) (_ : q z = y), closedBall (g z) η)
    (fun _ => convex_iInter₂ fun _ _ => convex_closedBall ..) <| q.surjective.forall.2 fun x => ⟨g x, by
    filter_upwards [q.isOpenQuotientMap.isOpenMap.image_mem_nhds (ball_mem_nhds x (half_pos r0))]
    rintro _ ⟨y, b, rfl⟩
    refine mem_iInter₂.2 fun z e => (near ?_).le
    have := ker (u := y * z⁻¹) (by simp [e])
    rw [← dist_mul_right _ _ z, inv_mul_cancel_right, one_mul] at this
    linarith [dist_triangle x y z, mem_ball'.1 b]⟩
  exact ⟨Z', q, φ, lie, fun z => mem_iInter₂.1 (h _) z rfl⟩

namespace Follows
variable (h : Follows S Λ ξ Q) (d : Diagonal Λ δ) (q : Onto Z Z') (lie : Z'.Lie) {w : ℕ}
include h

theorem to_kernel (o : IsOpenProfile φ) (wide : mass φ < w) :
    Λ.To (fun n => ((curves S).curve q lie).K w (Z'.shift (q (Z.real (ξ n))⁻¹) φ)) (low S Λ ξ (((curves S).curve q lie).K w φ)) := by
  simpa only [(curves S).act_K q lie _ o wide] using! (h.to_low ((curves S).mem_K q lie w φ)).1

include d

theorem low_sup (o : IsOpenProfile φ) (a : IsOpenProfile α) (wide : mass φ + mass α < w) :
    low S Λ ξ (((curves S).curve q lie).K w φ) ⊔ δ (((curves S).curve q lie).K w α) = ⊤ := by
  have x := Rules.mass_nonneg o.profile; have y := Rules.mass_nonneg a.profile
  refine ((h.to_kernel q lie o (by linarith)).sup (d.lim _)).unique (Λ.to_top.congr ?_)
  obtain ⟨R, r⟩ := (o.compact.union a.compact).exists_bound_of_continuousOn Z'.continuous_pos.continuousOn
  filter_upwards [h.far.eventually_gt_atTop (2 * R)] with n far
  have z : Z'.shift (q (Z.real (ξ n))⁻¹) φ ⊓ α = 0 := le_antisymm (fun z => not_lt.1 fun p => by
    have s := r _ (.inl (subset_tsupport φ (lt_min_iff.1 p).1.ne')); have t := r _ (.inr (subset_tsupport α (lt_min_iff.1 p).2.ne'))
    simp only [Real.norm_eq_abs, Flow.pos_mul, Flow.pos_inv, q.pos_hom, Z.pos_real, abs_le] at s t; linarith) (le_inf (o.shift _).nonneg a.nonneg)
  have := Rules.mass_sup_add_inf (o.shift (q (Z.real (ξ n))⁻¹)).profile a.profile
  rw [z, Rules.mass_zero, Rules.mass_shift] at this
  rw [← Motives.Curve.K_inf _ (o.shift _) a (by linarith), z, Motives.Curve.K_zero _ (Nat.cast_pos (α := ℝ).1 (by linarith))]

theorem vanishes {C} (o : IsOpenProfile φ) (c : Continuous φ) (a : Margin C φ α η) (wide : mass φ < w) {t : ℝ} (t0 : 0 < t) :
    let V := t • Q.part {u | t + η < φ (q u⁻¹)}; let N := low S Λ ξ (((curves S).curve q lie).K w φ); let K := δ (((curves S).curve q lie).K w α)
    ddeg V * distAt V N K = ddeg V * (rk K - rk N) := by
  intro V N K
  by_cases z : ddeg V = 0
  · simp [z]
  have T := h.to_kernel q lie o wide
  refine tendsto_nhds_unique ((tendsto_divisorDegree Λ V).mul (T.tendsto_distAt (d.lim _) z)) (((tendsto_divisorDegree Λ V).mul ((d.lim _).tendsto_rk.sub T.tendsto_rk)).congr' ?_)
  obtain ⟨R, r⟩ := ((eventually_cofinite.1 ((curves S).curve q lie).eventually_good).image fun p : Nat.Primes => Real.log p).bddAbove
  filter_upwards [h.far.eventually_gt_atTop (R + B)] with n far
  have m : MeasurableSet {u | t + η < φ (q u⁻¹)} := (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have k := m.inter (measurableSet_region Z B)
  have W := h.window m n
  simp only [V, map_smul, smul_eq_mul, mul_assoc]
  rw [← Integers.integral_locDist_mul _ _ W.nonneg t0, ← integral_weight, ← (W.preserving k).map_eq,
    integral_map measurable_snd.aemeasurable (Integers.measurable_locDist _ _ measurable_id' ((measurable_order _).const_mul t)).aestronglyMeasurable,
    W.degree_eq₂ k]
  refine congrArg _ ((setIntegral_const _).symm.trans (integral_congr_ae ?_))
  filter_upwards [W.order_marked k, ae_restrict_mem (measurableSet_marked S _ k),
    ae_restrict_of_ae (ae_weights (P := fun ω => ω.1 ∈ ((curves S).curve q lie).good → ∀ ψ, IsOpenProfile ψ → mass ψ < w →
      (∀ z, 0 < α z → α z + t / Z'.exp z ≤ ψ (z * (((curves S).curve q lie).frob ω)⁻¹)) →
        Motives.ReductionLE ω.2 (t * Real.log ω.1 / ω.1 * S.Θ.primes.ord ω.1 ω.2) (((curves S).curve q lie).K w ψ) (((curves S).curve q lie).K w α)).2
      fun p => ae_all_iff.2 fun g => (((curves S).curve q lie).crossing_all p g).mono fun _ k ψ o m => k w ψ α o a.isOpen m t t0)] with ω e x cross
  rw [e, ← mul_assoc, ← mul_div_assoc]
  refine (cross (not_not.1 fun b => by linarith [r ⟨_, b, rfl⟩, (log_mem x).1]) _ (o.shift _) (by simpa) fun z p => (a.crosses p t0 x.1).trans_eq ?_).symm
  rw [mul_inv_rev, inv_inv, Z.real_comm]
  simp [Flow.shift, (curves S).frob_curve, mul_assoc]

variable (e : Ext L₁ L') {Ω : SubField L'} (const : ∀ X : L₁.Sub Unit, Neutral X → Ω (e X)) (old : ∀ X : L.Sub Unit, S.E.field X → Ω (e (δ X)))
include const old

include lie in
theorem regular_bump (o : IsOpenProfile φ) (c : Continuous φ) (supp : ∀ z, B ≤ |Z'.pos z| → φ z = 0) :
    Regular Ω fun v => order (Q.map e).J v * φ (q ((Q.map e).ζ v)⁻¹) := by
  have co : Continuous fun z => φ (q z⁻¹) := by fun_prop
  obtain ⟨M, bound⟩ := o.compact.exists_bound_of_continuous c
  have j := integrable_order (Q.map e).J
  have i := j.mul_bdd (co.measurable.comp (Q.map e).measurable_ζ).aestronglyMeasurable (.of_forall fun _ => bound _)
  have total : ∫ v, order (Q.map e).J v * φ (q ((Q.map e).ζ v)⁻¹) = mass φ := by
    rw [← integral_weight, ← integral_map (Q.map e).measurable_ζ.aemeasurable co.aestronglyMeasurable, (Q.map e).preserving.map_eq,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z n => supp _ (by simpa [q.pos_hom] using not_lt.1 (mt abs_lt.1 n))]
    exact (integral_inv_eq_self (φ ∘ q) _).trans (q.mass_comp c.measurable)
  refine .of_tails i fun ε p => ?_
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt p ((∫ v, order (Q.map e).J v) + 1)
  have j0 : 0 ≤ ∫ v, order (Q.map e).J v := integral_nonneg (order_nonneg _)
  set C := (curves S).curve q lie
  obtain ⟨α, a⟩ := exists_margin C.toCurve o c η0
  obtain ⟨w, wide⟩ := exists_nat_gt (mass φ + mass α)
  have x := Rules.mass_nonneg o.profile; have y := a.pos
  have w0 : (0 : ℝ) < w := by linarith
  have wφ : mass φ < w := by linarith
  have wα : mass α < w := by linarith
  have full : low S Λ ξ (C.K w φ) ⊔ δ (C.K w α) = ⊤ := h.low_sup d q lie o a.isOpen wide
  have n : Neutral (low S Λ ξ (C.K w φ)) := (h.to_low ((curves S).mem_K q lie w φ)).2
  have k := (C.bdl_K a.isOpen wα).2 a.finite
  have b := δ.bdl_iff.2 k
  have n' := e.bdl_iff.2 n.1; have b' := e.bdl_iff.2 b
  refine ⟨sheaf (e (low S Λ ξ (C.K w φ))) ⊔ sheaf (e (δ (C.K w α))), _, mass α / w, by positivity,
    Class.sup _ (images_sheaf (const _ n)) (images_sheaf (old _ ((curves S).mem_K ..))), ?_, i.sub (j.mul_const η), ?_, ?_, ?_⟩
  · rw [Hom.map_sup, sat_sheaf n', sat_sheaf b', ← e.map_sup, full, Lax.map_top]
  · simp only [Pi.sub_apply, Function.comp_apply, sub_sub_cancel, abs_of_nonneg (mul_nonneg (order_nonneg ..) η0.le), integral_mul_const]; linarith
  · have r : rk (low S Λ ξ (C.K w φ)) = 1 - mass φ / w := tendsto_nhds_unique (h.to_kernel q lie o wφ).tendsto_rk
      (tendsto_const_nhds.congr fun _ => by rw [C.rk_K (o.shift _) (by simpa), Rules.mass_shift])
    have s := rk_sup_add_inf (low S Λ ξ (C.K w φ)) (δ (C.K w α))
    rw [full, r, δ.rk_eq, C.rk_K a.isOpen wα, ← eq_sub_iff_add_eq'] at s
    have steep := d.keeps.slopes (D := fun _ => 0) (w := comass α) (m := 0) Bdl.bot k bot_le
      (fun X x _ l => by simpa [deg, Degrees.vol_zero] using C.slopes_K a.isOpen wα x l) _ (Bdl.inf n.1 b) (by simp) inf_le_right
    have sum := height_sup_add_inf (sheaf (e (low S Λ ξ (C.K w φ)))) (sheaf (e (δ (C.K w α))))
    rw [← sheaf_inf n' b', height_sheaf n', height_sheaf b', height_sheaf (Bdl.inf n' b'), ← e.map_inf, e.ht_eq n.1, e.ht_eq b,
      e.ht_eq (Bdl.inf n.1 b), δ.ht_eq k, n.2] at sum
    simp only [deg, map_zero, Degrees.vol_zero, s, rk_top, Nat.card_unique, Nat.cast_one] at steep
    field_simp at steep
    have := C.ht_K a.isOpen wα a.finite
    have l : η ≤ ε := by nlinarith
    grw [total, div_mul_eq_mul_div, le_div_iff₀ w0, ← l, ← a.massMulComassAddLe]; nlinarith
  have one (t : ℚ) (t0 : (0 : ℝ) < t) : ∀ᵐ v, 0 < order (Q.map e).J v → t + η < φ (q ((Q.map e).ζ v)⁻¹) →
      lenTo (sheaf (e (δ (C.K w α)))) v (t * order (Q.map e).J v) = lenTo (sheaf (e (low S Λ ξ (C.K w φ))) ⊔ sheaf (e (δ (C.K w α)))) v (t * order (Q.map e).J v) := by
    let U := {u | t + η < φ (q u⁻¹)}
    have p := smul_div_nonneg t0.le ((Q.map e).nonneg U)
    have i := integrable_order ((t : ℝ) • (Q.map e).part U)
    have z := mul_distAt_eq p n' b'
    have s := lenMod_sheaf (.of_forall (order_nonneg ((t : ℝ) • (Q.map e).part U))) b'
    have k : ddeg ((t : ℝ) • (Q.map e).part U) * distAt ((t : ℝ) • (Q.map e).part U) (e (low S Λ ξ (C.K w φ))) (e (δ (C.K w α))) =
        ddeg ((t : ℝ) • (Q.map e).part U) * (rk (e (δ (C.K w α))) - rk (e (low S Λ ξ (C.K w φ)))) := by
      simpa only [Parts.map_part, ← map_smul, e.divisorDegree_div, e.distAt_eq, e.rk_eq] using h.vanishes d q lie o c a wφ t0
    rw [integral_order p] at s
    filter_upwards [ae_weight.1 ((Q.map e).order_open (U := U) (isOpen_lt continuous_const co)), order_smul ((Q.map e).nonneg U) t0.le,
      (integral_eq_iff_of_ae_le (integrable_lenTo (sheaf (e (δ (C.K w α)))) i) (integrable_lenTo (sheaf (e (low S Λ ξ (C.K w φ))) ⊔ _) i)
        (.of_forall fun v => lenTo_mono le_sup_right v le_rfl)).1 (by rw [lenMod] at z s; linarith)] with v a b c x y
    simpa only [b, a x y] using c
  filter_upwards [ae_all_iff.2 fun t => ae_all_iff.2 (one t)] with v k s ⟨s0, l⟩
  rw [Pi.sub_apply, ← mul_sub] at l
  have pos : 0 < order (Q.map e).J v := (order_nonneg ..).lt_of_ne fun z => by rw [← z] at l; linarith
  obtain ⟨t, t1, t2⟩ := exists_rat_btwn ((div_lt_iff₀' pos).2 l)
  replace k := k t (t1.trans_le' (by positivity)) pos (lt_sub_iff_add_lt.1 t2)
  rw [div_lt_iff₀ pos] at t1
  have := (le_lenTo_sub _ v s0 t1.le).trans (sub_le_sub k.ge (lenTo_mono le_sup_right v le_rfl))
  simp only [lenTo_sheaf b' v s0, lenTo_sheaf b' v (s0.trans t1.le), Emb.rk_eq, C.rk_K a.isOpen wα, Nat.card_unique, Nat.cast_one] at this
  nlinarith

theorem regular {V} (k : (Q.map e).probe.IsDiv V) : Regular Ω (order V) := by
  let R (g : Z → ℝ) := Regular Ω fun v => order (Q.map e).J v * g ((Q.map e).ζ v)
  have near {g} (i : Integrable g (area Z B)) (k : ∀ ε > 0, ∃ f, Integrable f (area Z B) ∧ R f ∧ ∫ z, |g z - f z| ∂area Z B ≤ ε) : R g := by
    have up {g : Z → ℝ} (i : Integrable g (area Z B)) : Integrable fun v => order (Q.map e).J v * g ((Q.map e).ζ v) := by
      simpa [order_nonneg] using (integrable_withDensity_iff_integrable_smul' (measurable_order _).ennreal_ofReal (by simp)).1
        ((Q.map e).preserving.integrable_comp_of_integrable i)
    refine .of_near (up i) fun ε p => ?_
    obtain ⟨f, j, r, l⟩ := k ε p
    refine ⟨_, up j, r, ?_⟩
    have m := (i.sub' j).abs.1
    rw [← (Q.map e).preserving.map_eq] at l m
    simpa only [← mul_sub, abs_mul, abs_of_nonneg (order_nonneg ..), integral_map (Q.map e).measurable_ζ.aemeasurable m, integral_weight] using l
  have int {g : Z → ℝ} (c : Continuous g) : Integrable g (area Z B) :=
    (c.continuousOn.integrableOn_compact (Z.isCompact_preimage_pos isCompact_Icc)).mono_set (preimage_mono Ioo_subset_Icc_self)
  have lie {Z' : Flow} (q : Onto Z Z') (lie : Z'.Lie) {φ : Z' → ℝ} (c : Continuous φ) (n : ∀ z, 0 ≤ φ z) : R fun z => φ (q z) := by
    refine near (g := fun z => φ (q z)) (int (by fun_prop)) fun ε p => ?_
    let ψ (t : ℝ) (z : Z') := min (φ z⁻¹) (t * max (B - |Z'.pos z|) 0)
    have co t : Continuous (ψ t) := by fun_prop
    have nn {t} (p : 0 ≤ t) z : 0 ≤ ψ t z := le_min (n _) (by positivity)
    have T := tendsto_integral_filter_of_dominated_convergence (μ := area Z B) (l := atTop) (F := fun t z => |φ (q z) - ψ t (q z⁻¹)|) (f := 0)
      (fun z => φ (q z)) (.of_forall fun _ => (int (by fun_prop)).1) ((eventually_ge_atTop 0).mono fun t p => .of_forall fun z => by
        rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg (by simp [ψ])]; exact sub_le_self _ (nn p _)) (int (by fun_prop))
      ((ae_restrict_mem (measurableSet_region Z B)).mono fun z m => tendsto_nhds_of_eventually_eq <|
        ((tendsto_id.atTop_mul_const (sub_pos.2 (abs_lt.2 m))).eventually_ge_atTop (φ (q z))).mono fun t l => by
          simp [ψ, q.pos_hom, (abs_lt.2 m).le, show φ (q z) ≤ t * (B - |Z.pos z|) from l])
    obtain ⟨t, l, t0⟩ := ((T.eventually_le_const (u := ε) (by simpa)).and (eventually_ge_atTop 0)).exists
    have supp z (l : B ≤ |Z'.pos z|) : ψ t z = 0 := by simp [ψ, l, n]
    exact ⟨fun z => ψ t (q z⁻¹), int (by fun_prop), h.regular_bump d q lie e const old (isOpenProfile_of (co t) (nn t0)
      (.intro (Z'.isCompact_setOf_pos_mem_Icc (-B) B) fun z k => supp z (not_le.1 (mt abs_le.1 k)).le)) (co t) supp, l⟩
  obtain ⟨g, C, m, mem, eq⟩ := k.out
  have i : Integrable g (area Z B) := .of_mem_Icc 0 C m.aemeasurable (.of_forall mem)
  refine Regular.congr (near i fun ε p => ?_) (eq.mono fun _ e => e.trans (mul_comm ..))
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt p (1 + (area Z B).real univ)
  obtain ⟨f, k, l, c, j⟩ := i.exists_hasCompactSupport_integral_sub_le η0
  obtain ⟨Z', q, φ, y, close⟩ := exists_lie_near S (k.uniformContinuous_of_continuous c) η0
  refine ⟨fun z => max (φ (q z)) 0, int (by fun_prop), lie q y (φ := fun z => max (φ z) 0) (by fun_prop) fun _ => le_max_right .., (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) ((i.sub' j).norm.add (integrable_const η)) (.of_forall fun z => ?_)).trans ?_⟩
  · have := close z; have := (mem z).1
    simp only [Pi.add_apply, Real.norm_eq_abs]; grind
  · rw [integral_add' (i.sub' j).norm (integrable_const _), integral_const, smul_eq_mul]; linarith

end Follows
end FiniteCoverTheory.Shadows.Low
