import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.Basic
import Gln.GaussianModel.FiniteCovers.Algebraicity.SeesawBundles.ClosedSublattices
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags MeasureTheory Filter Topology NeutralBundleDegrees

section
variable {α β : Type*} [PartialOrder α] [PartialOrder β] {Z : ℝ → α} {Y : ℝ → β} {f : ℝ → ℝ}

structure Stair (Z : ℝ → α) : Prop where
  anti : Antitone Z
  finite : (Set.range Z).Finite

namespace Stair

theorem const (a : α) : Stair fun _ => a := ⟨antitone_const, Set.finite_range_const⟩

theorem map (h : Stair Z) {f : α → β} (m : Monotone f) : Stair fun x => f (Z x) :=
  ⟨m.comp_antitone h.anti, Set.range_comp' f Z ▸ h.finite.image f⟩

theorem pair (h : Stair Z) (k : Stair Y) : Stair fun x => (Z x, Y x) :=
  ⟨fun _ _ le => ⟨h.anti le, k.anti le⟩, (h.finite.prod k.finite).subset (Set.range_pair_subset Z Y)⟩

theorem sub (h : Stair Z) (a : ℝ) : Stair fun x => Z (x - a) :=
  ⟨fun _ _ le => h.anti (sub_le_sub_right le a), h.finite.subset (Set.range_comp_subset_range _ Z)⟩

theorem locallyIntegrable (h : Stair Z) {f : α → ℝ → ℝ} (k : ∀ u, LocallyIntegrable (f (Z u))) :
    LocallyIntegrable fun x => f (Z x) x := by
  classical
  convert locallyIntegrable_finsetSum (μ := volume) h.finite.toFinset (f := fun a => (Z ⁻¹' {a}).indicator (f a))
    fun a m => ?_ with x
  · simp [Set.indicator_apply]
  · obtain ⟨u, rfl⟩ := h.finite.mem_toFinset.1 m
    exact (k u).indicator (Set.ordConnected_singleton.preimage_anti h.anti).measurableSet

end Stair

theorem intervalIntegrable (h : LocallyIntegrable f) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (h.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

theorem le_of_sq {a b c : ℝ} (le : a ≤ b) (h : ∀ t t', a ≤ t → t ≤ t' → t' ≤ b → f t' - f t ≤ c * (t' - t) ^ 2) : f b ≤ f a := by
  have (n : ℕ) : ∀ t t', a ≤ t → t ≤ t' → t' ≤ b → f t' - f t ≤ c * (t' - t) ^ 2 * 2⁻¹ ^ n := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      intro t t' x y z
      rw [pow_succ _ n]
      linarith [ih t ((t + t') / 2) x (by linarith) (by linarith), ih ((t + t') / 2) t' (by linarith) (by linarith) z]
  simpa using ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) two_inv_lt_one).const_mul _)
    fun n => this n a b le_rfl le le_rfl

theorem exists_grid (i : Integrable f) (p : ∀ x, 0 ≤ f x) {τ : ℝ} (pos : 0 < τ) (a : ℝ) (n : ℕ) :
    ∃ t ∈ Set.Ioc a (a + τ), ∑ j ∈ .range n, f (t + j * τ) ≤ (∫ x, f x) / τ := by
  have k (j : ℕ) := i.comp_add_right (j * τ)
  obtain ⟨t, m, le⟩ := exists_le_setAverage (μ := volume) (s := .Ioc a (a + τ)) (by simpa) (by simp)
    (integrable_finsetSum (.range n) fun j _ => k j).integrableOn
  refine ⟨t, m, le.trans ?_⟩
  rw [setAverage_eq, ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_finsetSum fun j _ =>
    (k j).intervalIntegrable, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left, smul_eq_mul, inv_mul_eq_div]
  gcongr
  have := intervalIntegral.sum_integral_adjacent_intervals (a := fun j => a + j * τ) (n := n) fun _ _ => i.intervalIntegrable
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (this.trans_le ?_)
  · rw [intervalIntegral.integral_comp_add_right]; congr 1; push_cast; ring
  · rw [intervalIntegral.integral_of_le (by gcongr; simp)]
    exact setIntegral_le_integral i (.of_forall p)

theorem interval_le (i : Integrable f) (p : ∀ x, 0 ≤ f x) {R : ℝ} (h : 0 ≤ R) : ∫ x in -R..R, f x ≤ ∫ x, f x :=
  (intervalIntegral.integral_of_le (neg_le_self h)).trans_le (setIntegral_le_integral i (.of_forall p))

end

section
variable {L M N : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] [CompleteLattice N] [GaussianFoundations.RankLattice N] [CompleteSpace N] {y z : GaussianFoundations.Flag L}

@[simp] theorem len_top : GaussianFoundations.rk (⊤ : L) = GaussianFoundations.rk (⊤ : L) := rfl

theorem stair (h : GaussianFoundations.Flag.IsFinite z) : Stair (⇑z) := ⟨GaussianFoundations.Flag.antitone z, h⟩

theorem eventually_top (h : Capped z) : ∀ᶠ x in atBot, z x = ⊤ :=
  let ⟨a, _, h⟩ := h.cap; (eventually_le_atBot a).mono fun _ => step_eq_top h

theorem eventually_bot (h : Capped z) : ∀ᶠ x in atTop, z x = ⊥ :=
  let ⟨_, b, h⟩ := h.cap; (eventually_gt_atTop b).mono fun _ => step_eq_bot h

theorem integrable_steps (h : GaussianFoundations.Flag.IsFinite z) (a b : ℝ) {f : L → L → ℝ → ℝ}
    (c : ∀ u, Continuous (f (z (u - a)) (z (u - b)))) (bot : ∀ x, f ⊥ ⊥ x = 0) (top : ∀ x, f ⊤ ⊤ x = 0) :
    Integrable fun x => f (z (x - a)) (z (x - b)) x := by
  refine ((((stair h).sub a).pair ((stair h).sub b)).locallyIntegrable (f := fun Z => f Z.1 Z.2) fun u =>
    (c u).locallyIntegrable).integrable_of_isBigO_atBot_atTop (g := (0 : ℝ → ℝ)) (g' := (0 : ℝ → ℝ)) (EventuallyEq.isBigO ?_)
    integrableAtFilter_zero (EventuallyEq.isBigO ?_) integrableAtFilter_zero
  · filter_upwards [eventually_top (FiniteCoverTheory.Flags.Simple.capped (FiniteCoverTheory.Flags.Simple.shift h a)), eventually_top (FiniteCoverTheory.Flags.Simple.capped (FiniteCoverTheory.Flags.Simple.shift h b))] with x p q
    simp_all
  · filter_upwards [eventually_bot (FiniteCoverTheory.Flags.Simple.capped (FiniteCoverTheory.Flags.Simple.shift h a)), eventually_bot (FiniteCoverTheory.Flags.Simple.capped (FiniteCoverTheory.Flags.Simple.shift h b))] with x p q
    simp_all

theorem add_apply_le_sup (y z : GaussianFoundations.Flag L) {a b t : ℝ} (h : a + b < t) : (y + z) t ≤ y a ⊔ z b :=
  GaussianFoundations.Flag.add_le_sup y z h.le

theorem continuous_call' (y z : GaussianFoundations.Flag L) : Continuous (GaussianFoundations.Flag.excess z y) := continuous_const.call continuous_const continuous_id

theorem integral_call (one : GaussianFoundations.rk (⊤ : L) = 1) (e : GaussianFoundations.Flag.mean y = GaussianFoundations.Flag.mean z) {s : ℝ} (h : 0 ≤ s) :
    ∫ t in -s..s, GaussianFoundations.Flag.excess z y t = (dist z y ^ 2 - dist y (clamp z y s) ^ 2 + s ^ 2) / 2 := by
  have c := continuous_call' y z
  have a := intervalIntegral.integral_Ioi_sub_Ioi (integrable_calls z y) h
  have b : ∫ t in -s..0, GaussianFoundations.Flag.excess z y t = ∫ t in 0..s, GaussianFoundations.Flag.excess y z t + t := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := s) (GaussianFoundations.Flag.excess z y)
    rw [neg_zero] at this
    refine this.symm.trans (intervalIntegral.integral_congr fun t _ => ?_)
    have := call_sub_rev z y t
    rw [one] at this
    linarith
  rw [intervalIntegral.integral_add ((continuous_call' z y).intervalIntegrable ..) (c.intervalIntegrable ..)] at a
  rw [intervalIntegral.integral_add ((continuous_call' z y).intervalIntegrable ..) intervalIntegral.intervalIntegrable_id,
    integral_id] at b
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (c.intervalIntegrable ..) (c.intervalIntegrable ..),
    dist_sq_clamp _ _ h, dist_sq_eq_calls]
  linarith

theorem call_sum {f : GaussianFoundations.Flag.Map L N} {g : GaussianFoundations.Flag.Map M N} (h : Shtuka₂.Indep f g) (x : GaussianFoundations.Flag L) (y z : GaussianFoundations.Flag M) (t : ℝ) :
    GaussianFoundations.Flag.excess (GaussianFoundations.Flag.map x f + GaussianFoundations.Flag.map z g) (GaussianFoundations.Flag.map x f + GaussianFoundations.Flag.map y g) t = GaussianFoundations.Flag.excess z y t := by
  simp only [add_comm (GaussianFoundations.Flag.map _ f)]
  refine excess_map_add_independent h.right (fun X u => ?_) t
  rw [map_apply_of_isSpec h.left.toIsSpec, h.symm.len_inf, h.left.rk_eq]

theorem call_le_add (one : GaussianFoundations.rk (⊤ : L) = 1) (y z y' z' : GaussianFoundations.Flag L) (t : ℝ) : GaussianFoundations.Flag.excess z y t ≤ GaussianFoundations.Flag.excess z' y' t + dist y y' + dist z z' := by
  have (y z : GaussianFoundations.Flag L) : dist₁ y z ≤ dist y z := le_of_sq_le_sq (by simpa [one] using d1_sq_le y z) dist_nonneg
  linarith [(abs_le.1 (call_distance y z y' z' t)).2, this y y', this z z']

theorem energy (one : GaussianFoundations.rk (⊤ : L) = 1) (y : GaussianFoundations.Flag L) : Integrable (fun x : ℝ => GaussianFoundations.Flag.excess y 0 x - if x ≤ 0 then GaussianFoundations.Flag.mean y - x else 0) ∧
    ∫ x : ℝ, (GaussianFoundations.Flag.excess y 0 x - if x ≤ 0 then GaussianFoundations.Flag.mean y - x else 0) = ‖y‖ ^ 2 / 2 := by
  have i (y z : GaussianFoundations.Flag L) := integrableOn_call y z 0
  have j : IntegrableOn (fun x => GaussianFoundations.Flag.excess 0 y (-x)) (.Iic 0) :=
    (integrableOn_Iic_iff_integrableOn_Iio).2 (IntegrableOn.comp_neg_Iio (by simpa using i y 0))
  have e (x : ℝ) : (GaussianFoundations.Flag.excess y 0 x - if x ≤ 0 then GaussianFoundations.Flag.mean y - x else 0) =
      (Set.Ioi 0).indicator (GaussianFoundations.Flag.excess y 0) x + (Set.Iic 0).indicator (fun x => GaussianFoundations.Flag.excess 0 y (-x)) x := by
    have := call_sub_rev 0 y x
    rw [one, GaussianFoundations.Flag.mean_zero] at this
    obtain h | h := le_or_gt x 0
    · simp [h, h.not_gt]; linarith
    · simp [h, h.not_ge]
  have a := (i 0 y).integrable_indicator measurableSet_Ioi
  have b := j.integrable_indicator measurableSet_Iic
  simp only [e]
  refine ⟨a.add b, ?_⟩
  rw [integral_add a b, integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iic, integral_comp_neg_Iic,
    neg_zero, ← integral_add (i ..) (i ..), ← dist_origin_left, dist_sq_eq_calls]
  ring

end

variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} {K : Cells 𝒟 G} [inst : Terms W K] [Nonempty G] {m : GaussianFoundations.Flag (W.Sub Unit)}
include inst

omit inst [Nonempty G] in
theorem pair_steps (y m : GaussianFoundations.Flag (W.Sub Unit)) : Integrable (fun t : ℝ => GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind (y t)) m - if t ≤ 0 then GaussianFoundations.Flag.mean m else 0) ∧
    GaussianFoundations.Flag.pair y m = ∫ t : ℝ, GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind (y t)) m - if t ≤ 0 then GaussianFoundations.Flag.mean m else 0 :=
  ⟨(integrates_layers y m).1, (integrates_layers y m).2.symm⟩

theorem energy_add (e : GaussianFoundations.Flag.mean m = 0) (y : GaussianFoundations.Flag (W.Sub Unit)) : Integrable (fun x => GaussianFoundations.Flag.excess m 0 x + x * GaussianFoundations.rk (y x)) ∧
    ∫ x, GaussianFoundations.Flag.excess m 0 x + x * GaussianFoundations.rk (y x) = (‖m‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
  have c (x : ℝ) : GaussianFoundations.Flag.excess y 0 x = GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind (y x)) (GaussianFoundations.Flag.shift y (-x)) := by
    rw [call_left, gap_eq_integral, (pair_layers _ _).2]
    refine congrArg _ (funext fun t => ?_)
    rw [GaussianFoundations.Flag.shift_apply, GaussianFoundations.Flag.zero_apply]
    split_ifs with h
    · rw [FiniteCoverTheory.Flags.exc_eq_zero_of_le le_top, inf_eq_left.2 (GaussianFoundations.Flag.antitone y (by linarith)), sub_self]
    · rw [GaussianFoundations.excess_of_ge₂ bot_le, inf_eq_right.2 (GaussianFoundations.Flag.antitone y (by linarith)), GaussianFoundations.rk_bot]
  have k (x : ℝ) : GaussianFoundations.Flag.excess m 0 x + x * GaussianFoundations.rk (y x) = (GaussianFoundations.Flag.excess m 0 x - if x ≤ 0 then GaussianFoundations.Flag.mean m - x else 0) +
      (GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind (y x)) y - if x ≤ 0 then GaussianFoundations.Flag.mean y else 0) - (GaussianFoundations.Flag.excess y 0 x - if x ≤ 0 then GaussianFoundations.Flag.mean y - x else 0) := by
    rw [c, GaussianFoundations.Flag.pair_shift_right, len_indic, e]; split_ifs <;> ring
  have a := energy total_eq m
  have b := energy total_eq y
  have p := pair_steps y y
  simp only [k]
  refine ⟨(a.1.add p.1).sub b.1, ?_⟩
  rw [integral_sub (a.1.fun_add p.1) b.1, integral_add a.1 p.1, a.2, b.2, ← p.2, GaussianFoundations.Flag.pair_self]
  ring

theorem deg_eq_integral [Finite G] {C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {z : GaussianFoundations.Flag (W.Sub Unit)} (h : IsMarking K.Split C) (e : ∀ v, GaussianFoundations.Flag.mean (C v) = 0)
    (s : GaussianFoundations.Flag.IsFinite z) (fin : ∀ x, extendedHeight (z x) ≠ ⊤) :
    Integrable (fun x => dg C (z x)) ∧ deg C z = ∫ x, dg C (z x) := by
  have := Fintype.ofFinite G
  obtain ⟨S, zero⟩ := h.supp
  have l (y : GaussianFoundations.Flag (W.Sub Unit)) := mass_eq_sum (A := S) (f := fun v => J v y (C v)) fun v m => by simp [zero v m]
  have j (v) := J_layers v z (C v)
  simp only [e, ite_self, sub_zero] at j
  have a (p : ℕ) := (integrable_finsetSum .univ fun γ _ => (j (p, γ)).1).div_const (Nat.card G : ℝ)
  have b := integrable_finsetSum S fun p _ => a p
  have i : Integrable fun x => (extendedHeight (z x)).toReal := by
    simpa using integrable_steps s 0 0 (f := fun Z _ _ => (extendedHeight Z).toReal) (fun _ => continuous_const) (by simp) (by simp)
  simp only [dg_eq_loc_sub_eht, deg, loc, l]
  refine ⟨b.sub i, ?_⟩
  rw [integral_sub b i, integral_finsetSum _ fun p _ => a p, height_eq,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => ENNReal.toReal_nonneg) i.1]
  simp only [integral_div, integral_finsetSum _ fun γ _ => (j (_, γ)).1, ← (j _).2, ENNReal.ofReal_toReal (fin _)]

end FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle
