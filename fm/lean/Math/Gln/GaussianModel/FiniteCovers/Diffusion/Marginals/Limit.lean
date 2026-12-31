import Gln.GaussianModel.FiniteCovers.Diffusion.Marginals.RankDegreeBound
import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.Completion
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Height

namespace FiniteCoverTheory.Diffusion.Marginal
open GaussianFoundations MeasureTheory Set Filter Topology
open GaussianFoundations.Flag (extendedHeight)

theorem ae_tendsto_best {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] (T : Super α) :
    ∀ᵐ u : ℝ, ∀ x : ℕ → α, (∀ n, T.P (x n)) → Tendsto (fun n => T.gap (-u) (x n)) atTop (𝓝 0) → Tendsto x atTop (𝓝 (T.best (-u))) := by
  have a : Antitone fun u => T.best (-u) := fun _ _ l => T.best_mono (neg_le_neg l)
  filter_upwards [(rk_strictMono.monotone.comp_antitone a).countable_not_continuousAt.ae_notMem volume] with u c x p t
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  have near := Metric.tendsto_nhds.1 (not_not.1 c) (ε / 4) (by positivity)
  obtain ⟨v, l, hv⟩ := near.exists_lt
  obtain ⟨w, k, hw⟩ := near.exists_gt
  simp only [Function.comp, Real.dist_eq, abs_lt] at hv hw
  filter_upwards [t.eventually_lt_const (u := (u - v) * (ε / 4)) (by nlinarith), t.eventually_lt_const (u := (w - u) * (ε / 4)) (by nlinarith)]
    with n h h'
  have h₁ : exc (x n) (T.best (-v)) ≤ ε / 4 :=
    le_of_mul_le_mul_left (by linarith [T.mul_excess_le_gap_add_gap (p n) (T.best_mem (-v)) (-u) (-v), T.gap_best (-v)]) (sub_pos.2 l)
  have h₂ : exc (T.best (-w)) (x n) ≤ ε / 4 :=
    le_of_mul_le_mul_left (by linarith [T.mul_excess_le_gap_add_gap (T.best_mem (-w)) (p n) (-w) (-u), T.gap_best (-w)]) (sub_pos.2 k)
  linarith [dist_eq_excess_add_excess (x n) (T.best (-u)), excess_triangle₄ (x n) (T.best (-v)) (T.best (-u)), excess_triangle₄ (T.best (-u)) (T.best (-w)) (x n),
    excess_of_ge₂ (T.best_mono (neg_le_neg l.le)), excess_of_ge₂ (T.best_mono (neg_le_neg k.le)), hv.2, hw.1]

variable {L : Lin} [World L] {S : Set Site} {U' U X : L.Sub Unit} {f G : L.Sub Unit → ℝ} {V : ℝ → L.Sub Unit} {m : ℝ}

theorem measurable_extendedHeight (a : Antitone V) : Measurable fun u => extendedHeight (V u) := by
  borelize (L.Sub Unit)
  refine Flag.lowerSemicontinuous_eheight.measurable.comp (measurable_of_countable_not_continuousAt
    ((rk_strictMono.monotone.comp_antitone a).countable_not_continuousAt.mono fun u => mt fun c => ?_))
  exact tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 c).congr fun v =>
    (Super.dist_of_total ((le_total u v).imp (a ·) (a ·))).symm)

theorem fatou {μ : Measure ℝ} {W : ℕ → ℝ → L.Sub Unit} {C : ℝ} (a : Antitone V) (an : ∀ n, Antitone (W n)) (b : ∀ n u, Bdl (W n u))
    (i : ∀ n, Integrable (fun u => ht (W n u)) μ) (l : ∀ n, ∫ u, ht (W n u) ∂μ ≤ C) (t : ∀ᵐ u ∂μ, Tendsto (W · u) atTop (𝓝 (V u))) :
    (∀ᵐ u ∂μ, Bdl (V u)) ∧ Integrable (fun u => ht (V u)) μ ∧ ∫ u, ht (V u) ∂μ ≤ C := by
  have h : ∫⁻ u, extendedHeight (V u) ∂μ ≤ .ofReal C := by
    refine (lintegral_mono_ae (t.mono fun u t => ?_)).trans ((lintegral_liminf_le (u := atTop) fun n => measurable_extendedHeight (an n)).trans
      (liminf_le_of_frequently_le' (.of_forall fun n => ?_)))
    · exact (Flag.lowerSemicontinuous_eheight.le_liminf (V u)).trans t.liminf_le_liminf_comp
    · simp only [Flag.eht_eq_ofReal_of_finiteHeight (b _ _), ← ofReal_integral_eq_lintegral_ofReal (i n) (.of_forall fun u => ht_nonneg (b n u))]
      exact ENNReal.ofReal_le_ofReal (l n)
  have n := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have fin := ae_lt_top (measurable_extendedHeight a) n
  have bdl := fin.mono fun _ h => Flag.eheight_ne_top.1 h.ne
  have e : (fun u => (extendedHeight (V u)).toReal) =ᵐ[μ] fun u => ht (V u) := bdl.mono fun _ b => by simp [Flag.eht_eq_ofReal_of_finiteHeight b, ht_nonneg b]
  refine ⟨bdl, (integrable_toReal_of_lintegral_ne_top (measurable_extendedHeight a).aemeasurable n).congr e, ?_⟩
  rw [← integral_congr_ae e, integral_toReal (measurable_extendedHeight a).aemeasurable fin]
  exact ENNReal.toReal_le_of_le_ofReal ((integral_nonneg fun u => ht_nonneg (b 0 u)).trans (l 0)) h

namespace Weight
variable (w : Weight S U' U m f)

def toSuper : Super (L.Sub Unit) where
  P := Within S U' U
  d := f
  nonempty := ⟨U, w.top⟩
  sup := .sup
  inf := .inf
  super := w.super
  bounded := ⟨f U, fun _ x => w.mono x.le⟩
  closed _ := isClosed_within.inter (isClosed_le continuous_const w.cont)

noncomputable def marginal (u : ℝ) : L.Sub Unit := w.toSuper.best (-u)

theorem anti : Antitone w.marginal := fun _ _ l => w.toSuper.best_mono (neg_le_neg l)
theorem mem (u : ℝ) : Within S U' U (w.marginal u) := w.toSuper.best_mem _

theorem gap_eq (u : ℝ) (X) : w.toSuper.gap (-u) X = f (w.marginal u) - u * rk (w.marginal u) - (f X - u * rk X) := by
  rw [Super.gap, Super.H_eq, ← marginal]; dsimp only [toSuper]; ring

theorem max (u : ℝ) (x : Within S U' U X) : f X - u * rk X ≤ f (w.marginal u) - u * rk (w.marginal u) :=
  sub_nonneg.1 (w.gap_eq u X ▸ w.toSuper.gap_nonneg x _)

theorem integral_rk : ∫ u in Ioo 0 m, (rk (w.marginal u) - rk U') = f U - f U' := by
  have := HarderNarasimhanLattice.HasSubgradient.integral (f := fun u => f (w.marginal u) - u * (rk (w.marginal u) - rk U')) (ρ := fun u => -(rk (w.marginal u) - rk U'))
    (fun u v => by linarith [w.max v (w.mem u)]) 0 m
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le w.nonneg, integral_Ioc_eq_integral_Ioo] at this
  linarith [w.max 0 w.top, w.max m w.bot, w.mono (w.mem 0).le, w.lip w.bot (w.mem m) (w.mem m).ge]

include w in
theorem dense (x : Within S U' U X) : X ∈ closure {B | Within S U' U B ∧ Bdl B} := by
  simpa only [inf_eq_left.2 x.le, sup_eq_right.2 x.ge] using map_mem_closure (f := fun B => U' ⊔ B ⊓ U) (t := {B | Within S U' U B ∧ Bdl B})
    (by fun_prop) (Splitting.mem_closure_on x.on) fun B b =>
      ⟨⟨(On S).sup w.bot.on ((On S).inf b.2 w.top.on), le_sup_left, sup_le w.subq.3 inf_le_right⟩, Bdl.sup w.subq.1 (Bdl.inf b.1 w.subq.2)⟩

theorem integral_ht (g : Bound S U' U m f G) : (∀ᵐ u ∂volume.restrict (Ioo 0 m), Bdl (w.marginal u)) ∧
    IntegrableOn (fun u => ht (w.marginal u)) (Ioo 0 m) ∧ ∫ u in Ioo 0 m, ht (w.marginal u) ≤ m * ht U' - (G U - G U') := by
  obtain ⟨η, -, p, t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose W b using fun n => w.exists_best (p n)
  refine fatou w.anti (fun n => (b n).anti) (fun n => (b n).bdl) (fun n => ((b n).integrable w w.nonneg le_rfl).1.mono_set Ioo_subset_Ioc_self)
    (fun n => ?_) (ae_restrict_of_ae ((ae_tendsto_best w.toSuper).mono fun u h => h _ (fun n => (b n).mem u) (tendsto_order.2
      ⟨fun _ l => .of_forall fun n => l.trans_le (w.toSuper.gap_nonneg ((b n).mem u) _), fun ε e => ?_⟩)))
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le w.nonneg]; exact (b n).integral_le w g
  · have := w.cont
    obtain ⟨B, ⟨x, y⟩, l⟩ := ((mem_closure_iff_frequently.1 (w.dense (w.mem u))).and_eventually
      ((Continuous.tendsto (f := fun B => f B - u * rk B) (by fun_prop) _).eventually_const_lt (sub_lt_self _ (half_pos e)))).exists
    filter_upwards [(t.mul_const (ht B)).eventually_lt_const (u := ε / 2) (by linarith)] with n h
    linarith [w.gap_eq u (W n u), (b n).max u x y, mul_nonneg (p n).le (ht_nonneg ((b n).bdl u))]

end Weight
end FiniteCoverTheory.Diffusion.Marginal
