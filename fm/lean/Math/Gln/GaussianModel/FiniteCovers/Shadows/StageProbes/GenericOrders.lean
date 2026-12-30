import Gln.GaussianModel.FiniteCovers.Shadows.StageProbes.DivisorParts
import Gln.GaussianModel.FiniteCovers.Shadows.StageProbes.RegularDivisors
import Gln.GaussianModel.Foundations.Graphs.Main
import Gln.GaussianModel.Foundations.CodesAndCurves.RichnessConsequences
import Gln.GaussianModel.Foundations.Curve.GenericPointExistence
import Gln.GaussianModel.Foundations.Motives.Limits.Extensions

noncomputable section
namespace FiniteCoverTheory.Shadows.Low
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Motives MeasureTheory Set Filter Topology TopologicalSpace Metric
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Z : Flow} {B x : ℝ} {ι κ I : Type} [Finite ι] [Finite κ]

theorem eventually_dist_val {V : I → L.Div} (s : GaussianFoundations.Probe.Separate V) {X Y : L.Sub ι} (a : Bdl X) (b : Bdl Y) :
    ∀ᶠ i in cocountable, ∀ᵐ v ∂weight (V i), dist (val v X) (val v Y) = dist X Y := by
  have none (n : ℕ) : ∀ᶠ i in cocountable, GaussianFoundations.Probe.loss ((1 / (n + 1) : ℝ) • V i) X Y = 0 :=
    mem_cocountable.2 ((s.smul fun _ => by positivity).summable a b).countable_support
  filter_upwards [eventually_countable_forall.2 none] with i z
  refine (integral_eq_iff_of_ae_le (.of_mem_Icc 0 _ (continuous_dist_val X Y).aemeasurable (.of_forall fun v => ⟨dist_nonneg, (val v).dist_le X Y⟩))
    (integrable_const _) (.of_forall fun v => (val v).dist_le X Y)).1 ?_
  rw [integral_weight, integral_weight, integral_mul_const, integral_order (s.nonneg i)]
  refine tendsto_nhds_unique ((Places.tendsto_distAt (s.nonneg i) X Y).comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    .of_forall fun n => mem_Ioi.2 Nat.one_div_pos_of_nat⟩)) (tendsto_const_nhds.congr fun n => ?_)
  simpa only [GaussianFoundations.Probe.loss, GaussianFoundations.Probe.lenDist, map_smul, smul_eq_mul, mul_assoc, sub_eq_zero, mul_right_inj' (Nat.one_div_pos_of_nat (α := ℝ)).ne']
    using! z n

theorem exists_normal [Uncountable I] (c : GaussianFoundations.Curve L Z) {V : I → L.Div} (s : GaussianFoundations.Probe.Separate V) {Y : I → Z → L.Sub Unit} {σ : I → L.Place → Z}
    (const : ∀ i z, c.C (Y i z)) (pure : ∀ i, ∀ᵐ v ∂weight (V i), ∀ z, val v (c.A z) = val v (Y i (z * σ i v))) :
    ∃ (i : I) (y : c.Point), y.Normal ∧ ∀ᵐ v ∂weight (V i), y.Pure v (σ i v) := by
  obtain ⟨P, alg, count, normal⟩ := c.eventually_iff.1 (GaussianFoundations.Curve.normal (c := c))
  obtain ⟨D, G, l, cD, cG, one, le⟩ := c.exists_over alg count
  have := cG.to_subtype
  obtain ⟨i, k⟩ := (eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun g : Fin n → G =>
    (eventually_countable_ball (cD (Fin n × Unit))).2 fun K m => eventually_countable_forall.2 fun j =>
      eventually_dist_val s (Bdl.pi fun k => c.isBundle_of_expr (c.expr_copy (g k) (denseSeq (Fin n → Z) j k))) (c.finiteHeight_of_const (l m))).exists
  obtain z | _ := eq_zero_or_neZero (weight (V i))
  · exact ⟨i, (GaussianFoundations.Curve.normal (c := c)).exists.imp fun _ n => ⟨n, by simp [z]⟩⟩
  obtain ⟨v, p, k⟩ := ((pure i).and (ae_all_iff.2 fun n => ae_all_iff.2 fun g => (ae_ball_iff (cD _)).2 fun K m => ae_all_iff.2 (k n g K m))).exists
  obtain ⟨y, dom, e⟩ := c.exists_point l one ⟨const i, fun n g z K hg m => by
    have co := c.continuous
    have con : Continuous fun z : Fin n → Z => Lin.Sub.pi fun k => perm (g k) (c.A (z k)) := by fun_prop
    have d := congrFun ((denseRange_denseSeq _).equalizer (((val v).continuous.comp con).dist continuous_const) (con.dist continuous_const)
      (funext (k n (fun k => ⟨g k, hg k⟩) K m))) fun k => z k * (σ i v)⁻¹
    have e : val v (Lin.Sub.pi fun k => perm (g k) (c.A (z k * (σ i v)⁻¹))) = val v (Lin.Sub.pi fun k => perm (g k) (Y i (z k))) := by
      simp [val_perm, p]
    have r := congrArg rk e
    rw [Function.comp_apply, e, c.dist_val_const v (Class.pi _ fun _ => c.const_perm.2 (const ..)) (l m)] at d
    simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq] at d r
    linarith [c.rk_translate (σ i v)⁻¹ n g z K (l m)]⟩ p
  exact ⟨i, y, normal y (dom ▸ le), by simpa only [GaussianFoundations.Curve.Point.Pure, e] using pure i⟩

def filled (J : L.Div) (x : ℝ) (f : Mat ι κ) (X : L.Sub ι) (v : L.Place) : ℝ := ∫ t in 0..1, (Nat.card κ - tailOf f X v (t * (x * order J v)))

theorem galois_filled {c : GaussianFoundations.Curve L Z} {y : c.Point} {P : Probe L Z} {Ω : SubField L} (n : y.Normal) (pure : ∀ᵐ v ∂P.μ, y.Pure v (P.ζ v)⁻¹)
    (alg : Ω.toClass ≤ c.Alg) (r : Regular Ω (order P.J)) (x) (f : Mat ι κ) {X} (a : c.Alg X) : P.Galois (filled P.J x f X) := by
  obtain z | _ := eq_zero_or_neZero P.μ
  · exact ⟨0, measurable_const, by simp [z]⟩
  have pos : ∀ᵐ v ∂P.μ, 0 < y.unit v := (P.ae_of n.ae_unit_pos).mp (pure.mono fun _ p h => h ⟨_, trivial, p⟩)
  obtain ⟨w, w0⟩ := pos.exists
  have tails {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} (a : c.Alg X) :
      ∃ G : Z × ℝ → ℝ, Measurable G ∧ ∀ᵐ v ∂P.μ, ∀ t, tailOf f X v (y.unit v * t) = G (P.ζ v, t) := by
    have m := measurable_uncurry_of_continuous_of_measurable (u := fun u t => tailOf f (c.tr u X) w t)
      (fun _ => (continuous_tailOf ..).comp (c.continuous_tr X)) fun _ => (antitone_tailOf ..).measurable
    refine ⟨_, m.comp (f := fun p : Z × ℝ => (p.1⁻¹ * (y.offset w)⁻¹, y.unit w * (Z.exp (p.1⁻¹ * (y.offset w)⁻¹) * p.2))) (by fun_prop), ?_⟩
    filter_upwards [pure, pos] with v p v0 t using (n.tailOf_tr v0 w0 (by simp [p.offset_eq]) f a t).symm
  obtain ⟨ρ, m, ratio⟩ : P.Galois fun v => order P.J v / y.unit v := .of_errors y.unit fun ε p => by
    obtain ⟨I, m, d⟩ := r.exists_locLen (integrable_order _) (order_nonneg _) p
    refine ⟨fun v => locLen I v / y.unit v, ?_, _, ((integrable_locLen I).sub (integrable_order _)).abs, fun _ => abs_nonneg _, d,
      pos.mono fun v p => by rw [← sub_div, abs_div, abs_of_pos p]; rfl⟩
    obtain ⟨_, _, X, f, o, b, e⟩ := images_iff.1 m
    obtain ⟨G, m, t⟩ := tails f (alg o)
    refine ⟨_, ((m.sub_const (sheafCorank I)).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable, ?_⟩
    filter_upwards [t, pos] with v t p
    simp [← t, tailOf_eq f b, e, integral_comp_mul_left_Ioi (tail I v · - sheafCorank I) 0 p, locLen, div_eq_inv_mul]
  obtain ⟨G, g, t⟩ := tails f a
  refine ⟨_, ((Measurable.stronglyMeasurable (f := fun p : Z × ℝ => Nat.card κ - G (p.1, p.2 * (x * ρ p.1))) (by fun_prop)).integral_prod_right'
    (ν := volume.restrict (Ioc 0 1))).measurable, ?_⟩
  filter_upwards [t, pos, ratio] with v t p r
  simp only [filled, intervalIntegral.integral_of_le zero_le_one, ← t, ← r]
  congr! 4; field_simp

theorem Parts.galois_of_map (Q : Parts L Z B) (e : Ext L L') (p : 0 < x) {f : Mat ι κ} {X} (h : (Q.map e).probe.Galois (filled (Q.map e).J x f (e X))) :
    Q.probe.Galois (filled Q.J x f X) := by
  let i := Ext.id (L := L)
  have o : (SubspaceLimitRule.ofSpan e i).Over (Q.map e).J Q.J (weight (Q.map e).J) (weight Q.J) := ⟨(Q.map e).nonneg _, Q.nonneg _, SubspaceLimitRule.mem_ofSpan e i Q.J, rfl, rfl⟩
  let R : Set ((countableBasis Z → ℝ) × Z) := {p | ∀ U : countableBasis Z, (p.2 ∈ U.1 → p.1 U ≠ 0) ∧ (p.1 U ≠ 0 → p.2 ∈ closure U.1)}
  have op (U : countableBasis Z) := isOpen_of_mem_countableBasis U.2
  have mem {L} [World L] [Sheaves L] [Places L] (Q : Parts L Z B) : ∀ᵐ v ∂weight Q.J, (fun U : countableBasis Z => order (Q.part U) v / order Q.J v, Q.ζ v) ∈ R :=
    ae_all_iff.2 fun U => by
      filter_upwards [Q.order_open (op U), Q.locates.mem (op U).measurableSet, Q.probe.ae_good] with v a b g
      exact ⟨fun m => div_ne_zero (a m ▸ g.pos.ne') g.pos.ne', fun n => b (div_ne_zero_iff.1 n).1⟩
  obtain ⟨Φ, -, inv, same⟩ := (Joint.Same.pi fun U : countableBasis Z =>
    o.same_order ((Q.map e).nonneg U) (Q.nonneg U) (SubspaceLimitRule.mem_ofSpan e i (Q.part U))).exists_of_unique (R := R)
    (measurableSet_setOfPred.2 (.forall fun U =>
      have m : Measurable fun p : (countableBasis Z → ℝ) × Z => p.1 U ≠ 0 := by fun_prop
      (((op U).measurableSet.mem.comp measurable_snd).imp m).and (m.imp ((measurableSet_closure (s := U.1)).mem.comp measurable_snd))))
    (fun a m b m' e => Prod.ext e (not_not.1 fun n => by
      obtain ⟨U, u, k, l⟩ := (isBasis_countableBasis Z).exists_closure_subset (isOpen_ne.mem_nhds n)
      exact l ((m' ⟨U, u⟩).2 (e ▸ (m ⟨U, u⟩).1 k)) rfl)) (mem (Q.map e))
  have meas {L} [World L] [Sheaves L] [Places L] (J : L.Div) X : Measurable (filled J x f X) := by
    unfold filled; simp only [intervalIntegral.integral_of_le zero_le_one]
    have := measurable_order J
    exact (Measurable.stronglyMeasurable (f := fun p : L.Place × ℝ => Nat.card κ - tailOf f X p.1 (p.2 * (x * order J p.1)))
      (by fun_prop)).integral_prod_right'.measurable
  obtain ⟨g, m, k⟩ := h
  exact ⟨g, m, ((((o.law_tailOf (SubspaceLimitRule.to_ofSpan e i X) f p).same (meas _ _) (meas _ _)).prod
    (same.congr (.of_forall fun _ => rfl) ((mem Q).mono fun _ => inv _))).ae_iff (P := fun p => p.1 = g p.2)
      (measurableSet_eq_fun measurable_fst (m.comp measurable_snd))).1 k⟩

end FiniteCoverTheory.Shadows.Low
