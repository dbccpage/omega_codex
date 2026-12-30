import Gln.GaussianModel.AllRanks.Chart.Linear

noncomputable section

namespace Grand.Series.Twist
open MeasureTheory Filter Topology 𝔸 Set Chain Tube
open Matrix hiding vec

variable {n : ℕ} (g : GL (Fin n) 𝔸) (c : Chain n) (M M' : ℕ) [NeZero M] [NeZero M'] {s t : ℝ} {w : Fin n → 𝔸}

theorem finite_gl (w : Fin n → 𝔸) : finite (g.1 *ᵥ w) = (finiteGL g).1 *ᵥ finite w := finite_mulVec ..

theorem gl_vec (u y) : g.1 *ᵥ vec u y = vec (WithLp.toLp 2 ((realGL g).1 *ᵥ u)) ((finiteGL g).1 *ᵥ y) := 𝔸.mulVec_vec ..

def track (t : ℝ) : ℝ := (g • c).time M (c.radius M' t)

variable {g c M M'}

theorem atomic_smul : (g • c).Atomic s ↔ c.Atomic s := (c.carries_smul g).atomic

omit [NeZero M] [NeZero M'] in
theorem track_mem (m : t ∈ c.times M') : track g c M M' t ∈ (g • c).times M := (atomic_smul.2 (c.atomic_radius m)).time_mem M

omit [NeZero M] in
theorem image_track : track g c M M' '' c.times M' = (g • c).times M := Subset.antisymm (fun _ ⟨_, m, e⟩ => e ▸ track_mem m) fun _ m => by
  obtain ⟨s, S, rfl⟩ := exists_time _ m
  exact ⟨_, (atomic_smul.1 S).time_mem M', by rw [track, (atomic_smul.1 S).radius_time M']⟩

theorem strictMonoOn_track : StrictMonoOn (track g c M M') (c.times M') :=
  ((g • c).timed M).mono.comp (c.strictMonoOn_radius M') fun _ m => atomic_smul.2 (c.atomic_radius m)

omit [NeZero M'] in
theorem mem_group_track (m : t ∈ c.times M') : g.1 *ᵥ w ∈ (g • c).group M (track g c M M' t) ↔ w ∈ c.group M' t := by
  rw [track, (atomic_smul.2 (c.atomic_radius m)).group_time M, c.group_of_mem m]
  exact (c.carries_smul g).mem_stab_iff

theorem before_track (m : t ∈ c.times M') (φ) :
    c.before M' t (g⁻¹ • φ) = (g • c).before M (track g c M M' t) φ + φ 0 * c.G (g⁻¹ • origin n) := by
  rw [before_eq_upto _ _ m, before_eq_upto _ _ (track_mem m), track, (atomic_smul.2 (c.atomic_radius m)).radius_time M]
  exact eq_add_of_sub_eq ((c.carries_smul g).upto_eq ..).symm

theorem track_eq (z : c.z = 0) (m : t ∈ c.times M')
    (e : ∀ w ∈ c.group M' t, real w = 0 → ((finiteGL g).1 *ᵥ finite w ∈ lattice _ M ↔ finite w ∈ lattice _ M')) :
    track g c M M' t + c.G (g⁻¹ • origin n) = t := by
  obtain ⟨s, S, rfl⟩ := exists_time _ m
  rw [S.group_time M'] at e
  rw [track, S.radius_time M']
  have h := c.carries_smul g
  have := ((((g • c).timed M).tendsto.sub (c.timed M').tendsto).add (c.tendsto_upto_atBot (φ := g⁻¹ • origin n - origin n) (by simp))).add_const (c.time M' s)
  rw [sub_zero, zero_add, zero_add] at this
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds this ((eventually_le_atBot s).mono fun a l => ?_)
  have u := (beginsSharp _ ((c.smul_z g).trans z)).time_sub M (atomic_smul.2 S) l
  have v := (c.beginsSharp z).time_sub M' S l
  rw [← show _ = (g • c).fwd.green a s from h a s, map_measureReal_apply (continuous_mulVec _).measurable (isCompact_box ..).measurableSet,
    measureReal_congr (t := box 0 M')] at u
  · simp only [show ∀ φ, (g • c).upto a φ = _ from h.upto_eq a, origin_zero, map_sub]; linarith
  filter_upwards [(c.beginsSharp z).ae_mem S a] with w m
  have r : real (g.1 *ᵥ w) = 0 ↔ real w = 0 :=
    ⟨fun r => by simpa [real_mulVec _ (g.1 *ᵥ w), r, -mulVec_mulVec] using congrArg real (show w = g⁻¹.1 *ᵥ g.1 *ᵥ w by rw [mulVec_mulVec, g.inv_mul, one_mulVec]),
      fun r => by rw [real_mulVec, r, map_zero]⟩
  exact propext (mem_box_zero.trans (.trans (by rw [r, finite_gl]; exact and_congr_right (e w m)) mem_box_zero.symm))

variable (g c M M') in
theorem change_track (f : ℝ → ℝ) (φ) :
    ∫ t in (g • c).times M, f t * (g • c).mass M t φ = ∫ t in c.times M', f (track g c M M' t) * c.mass M' t (g⁻¹ • φ) ∧
    (IntegrableOn (fun t => f t * (g • c).mass M t φ) ((g • c).times M) ↔ IntegrableOn (fun t => f (track g c M M' t) * c.mass M' t (g⁻¹ • φ)) (c.times M')) := by
  have up (r s φ) : (g • c).upto r φ - (g • c).upto s φ = c.upto r (g⁻¹ • φ) - c.upto s (g⁻¹ • φ) :=
    (congrArg₂ _ ((c.carries_smul g).upto_eq r φ) ((c.carries_smul g).upto_eq s φ)).trans (sub_sub_sub_cancel_right ..)
  have key (t) (m : t ∈ c.times M') : ∃ v ≥ 0, v * (g • c).mass M (track g c M M' t) φ = c.mass M' t (g⁻¹ • φ) ∧
      (c.Regular (𝓝[≠] c.radius M' t) (c.radius M' t) → (g • c).Regular (𝓝[≠] c.radius M' t) (c.radius M' t) → HasDerivAt (track g c M M') v t) := by
    obtain ⟨s, S, rfl⟩ := exists_time _ m
    have S' := (atomic_smul (g := g)).2 S
    obtain ⟨β, ne⟩ := (g • c).exists_mass_ne_zero M (S'.time_mem M)
    have lim {l} (a : c.Regular l s) (b : (g • c).Regular l s) : Tendsto (fun r => ((g • c).time M r - (g • c).time M s) / (c.time M' r - c.time M' s)) l
        (𝓝 (c.mass M' (c.time M' s) (g⁻¹ • β) / (g • c).mass M ((g • c).time M s) β)) :=
      ((a M' (g⁻¹ • β)).div (b M β) ne).congr' (((b M β).eventually_ne ne).mono fun r z => by
        rw [Pi.div_apply, ← up]; exact div_div_div_cancel_left' _ _ (div_ne_zero_iff.1 z).1)
    rw [track, S.radius_time M']
    have right := eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds (s := Ioi s) S.eventually)
    refine ⟨_, ge_of_tendsto (lim S.regular S'.regular) (right.mono fun r h => ?_), tendsto_nhds_unique_of_eventuallyEq
      ((lim S.regular S'.regular).mul (S'.regular M φ)) (S.regular M' _) (right.mono fun r h => ?_), fun a b => c.hasDerivAt_radius M' S (lim a b)⟩
    · exact div_nonneg (sub_pos.2 (((g • c).timed M).mono S' (atomic_smul.2 h.2) h.1)).le (sub_pos.2 ((c.timed M').mono S h.2 h.1)).le
    · dsimp only
      rw [up, mul_comm, div_mul_div_cancel₀ (sub_pos.2 (((g • c).timed M).mono S' (atomic_smul.2 h.2) h.1)).ne']
  choose! v pos eq der using key
  have := Slope.change (w := v) (c.isOpen_times M').measurableSet ((c.countable_not_regular.union (g • c).countable_not_regular).image (c.time M'))
    (strictMonoOn_track (g := g) (M := M)).injOn (fun t m => der t m.1 (by_contra fun no => m.2 ⟨_, .inl ⟨c.atomic_radius m.1, no⟩, c.time_radius m.1⟩)
      (by_contra fun no => m.2 ⟨_, .inr ⟨atomic_smul.2 (c.atomic_radius m.1), no⟩, c.time_radius m.1⟩)) fun t => f t * (g • c).mass M t φ
  have e : EqOn (fun t => |v t| * (f (track g c M M' t) * (g • c).mass M (track g c M M' t) φ)) (fun t => f (track g c M M' t) * c.mass M' t (g⁻¹ • φ)) (c.times M') :=
    fun t m => by simp only [abs_of_nonneg (pos t m), mul_left_comm (v t), eq t m]
  rwa [image_track, setIntegral_congr_fun (c.isOpen_times M').measurableSet e, integrableOn_congr_fun e (c.isOpen_times M').measurableSet] at this

theorem half_track {W : AtomicBall n (.sym M') → ℝ} {φ : Test (Fin n) ℝ} {a b κ θ : ℝ} (fit : (Window.sym M').Fits ⇑(g⁻¹ • φ)) (lt : a < b)
    (mass : ∀ t ∈ Ico a b, t ∈ (g • c).times M ∧ (g • c).mass M t φ = θ)
    (e : ∀ t ∈ c.times M', W (c.ball _ t) = if track g c M M' t < a then W 0 else if track g c M M' t < b then κ else 0) :
    half W (g⁻¹ • φ) c = W 0 * ((g • c).before M a φ + φ 0 * c.G (g⁻¹ • origin n)) + κ * (b - a) * θ := by
  obtain ⟨s, m, rfl⟩ := (image_track (M' := M')).ge (mass a ⟨le_rfl, lt⟩).1
  obtain ⟨u, v⟩ := change_track g c M M' ((Ico (track g c M M' s) b).indicator fun _ => κ) φ
  rw [show (fun t => (Ico (track g c M M' s) b).indicator (fun _ => κ) t * (g • c).mass M t φ) = (Ico (track g c M M' s) b).indicator fun _ => κ * θ from
    funext fun t => by by_cases h : t ∈ Ico (track g c M M' s) b; exacts [by simp only [indicator_of_mem h, (mass t h).2], by simp only [indicator_of_notMem h, zero_mul]]] at u v
  replace v := (integrable_indicator_iff (c.isOpen_times M').measurableSet).2 <|
    v.1 ((integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const measure_Ico_lt_top.ne)).integrableOn
  rw [setIntegral_indicator measurableSet_Ico, inter_eq_right.2 fun t h => (mass t h).1, setIntegral_const, Real.volume_real_Ico_of_le lt.le,
    ← integral_indicator (c.isOpen_times M').measurableSet] at u
  have i := ((integrable_indicator_iff measurableSet_Iic).2 (c.integrableOn_Iic M' m (g⁻¹ • φ))).const_mul (W 0)
  have ae : (fun t => W 0 * (Iic s).indicator (fun t => c.mass M' t (g⁻¹ • φ) - (g⁻¹ • φ) 0) t +
      (c.times M').indicator (fun t => (Ico (track g c M M' s) b).indicator (fun _ => κ) (track g c M M' t) * c.mass M' t (g⁻¹ • φ)) t) =ᵐ[volume]
      fun t => (c.times M').indicator (fun t => W (c.ball _ t) * (c.ball (.sym M') t).mass ⇑(g⁻¹ • φ)) t - (Iic s).indicator (fun _ => W 0 * (g⁻¹ • φ) 0) t := by
    filter_upwards [Measure.ae_ne volume s] with t ne
    by_cases h : t ∈ c.times M'
    · have o := (strictMonoOn_track (g := g) (M := M)).lt_iff_lt h m
      rw [indicator_of_mem h, indicator_of_mem h]
      simp only [indicator_apply, e t h, ← c.mass_eq_ball (.sym M') h fit, mem_Ico, ← not_lt (b := track g c M M' s), o, mem_Iic, ne.le_iff_lt]
      by_cases l : t < s <;> simp only [l, ite_true, ite_false, not_true, not_false_iff, false_and, true_and] <;> ring
    · simp [h, show ¬t ≤ s from fun l => h (c.isLowerSet_times M' l m)]
  rw [half, total, Tube.mass_zero, (integral_origin ((i.fun_add v).congr ae)).2, ← integral_congr_ae ae, integral_add i v, ← u, integral_const_mul,
    integral_indicator measurableSet_Iic, ← before_track m, before, smul_eq_mul]
  ring

end Grand.Series.Twist
