import Gln.GaussianModel.AllRanks.Chain.Times

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Set

variable {n j : ℕ} (c : Chain n) {φ : Test (Fin n) ℝ} {a b s t : ℝ} {x : Fin n → 𝔸} {f : (Fin n → 𝔸) → ℝ}

open Classical in
def measure (M : ℕ) (t : ℝ) : Measure (Fin n → 𝔸) :=
  if h : ∃ j, ∃ b : BlurredBall n j, c.IsSmoothedChain b then (h.choose_spec.choose.flow (t / c.z)).measure
  else if h : t ∈ c.times M then let ν := (exists_isHaarOf (c.lineless_group h).closed).choose; ENNReal.ofReal (ν.real (zeroAtom n M))⁻¹ • ν else 0

variable {c} in
theorem IsSmoothedChain.measure_eq {b : BlurredBall n j} (h : c.IsSmoothedChain b) (M t) : c.measure M t = (b.flow (t / c.z)).measure :=
  have e : ∃ j, ∃ b : BlurredBall n j, c.IsSmoothedChain b := ⟨j, b, h⟩
  (dite_eq_left e).trans (e.choose_spec.choose_spec.flow_measure_eq h t)

theorem exists_measure_eq {M} (z : c.z = 0) (h : t ∈ c.times M) : ∃ ν, IsHaarOf (c.group M t) ν ∧ c.measure M t = ENNReal.ofReal (ν.real (zeroAtom n M))⁻¹ • ν :=
  ⟨_, (exists_isHaarOf (c.lineless_group h).closed).choose_spec, (dite_eq_right fun ⟨_, _, b⟩ => b.z_pos.ne' z).trans (dite_eq_left h)⟩

theorem measure_of_sharp {M} (z : c.z = 0) (h : t ∉ c.times M) : c.measure M t = 0 := (dite_eq_right fun ⟨_, _, b⟩ => b.z_pos.ne' z).trans (dite_eq_right h)

theorem exists_fits (φ : Test (Fin n) ℝ) (M : ℕ) [NeZero M] : ∃ N : Window, N.Fits φ ∧ M ∣ N.mod :=
  have : NeZero φ.level := ⟨φ.level_ne_zero⟩; ⟨.of φ.level (φ.level * M), Window.fits_of_level dvd_rfl (dvd_mul_right _ _), dvd_mul_left _ _⟩

theorem integrable (M : ℕ) (t) (φ : Test (Fin n) ℝ) : Integrable φ (c.measure M t) := by
  obtain k | ⟨_, b, k⟩ := c.sharp_or_blurred; swap
  · exact k.measure_eq M t ▸ BlurredBall.integrable _ φ
  by_cases h : t ∈ c.times M; swap
  · simp [c.measure_of_sharp k.z_eq_zero h]
  obtain ⟨ν, H, e⟩ := c.exists_measure_eq k.z_eq_zero h
  obtain ⟨N, F, -⟩ := exists_fits φ 1
  obtain ⟨b, l, B⟩ := (c.atomic_radius h).exists_gt
  have := H.finite
  rw [e]
  refine ((c.lineless_group h).integrable H.ae_mem H.map_add F ?_).smul_measure ENNReal.ofReal_ne_top
  rw [c.group_of_mem h, ← summable_mul_left_iff (ENNReal.toReal_pos (k.box_ne_zero B l (NeZero.ne (N.mod : ℚ))) (isCompact_box ..).measure_ne_top).ne']
  exact ((B.lineless.hasSum (k.ae_mem B (c.radius M t)) F (c.fwd.integrable ..)).summable.subtype _).congr fun x => by
    rw [← measure_above (H := c.fwd.stab (c.radius M t)) (fun _ m => m _ b le_rfl) x.2]; rfl

def mass (M : ℕ) (t : ℝ) : Test (Fin n) ℝ →ₗ[ℝ] ℝ :=
  ⟨⟨fun φ => ∫ x, φ x ∂c.measure M t, fun φ ψ => integral_add (c.integrable M t φ) (c.integrable M t ψ)⟩, fun a _ => integral_smul a _⟩

theorem mass_apply (M t φ) : c.mass M t φ = ∫ x, φ x ∂c.measure M t := rfl

variable (N : Window) (M : ℕ) [NeZero M]

theorem measure_of_notMem (h : t ∉ c.times M) : c.measure M t = 0 :=
  c.measure_of_sharp (c.z_nonneg.eq_or_lt'.resolve_right fun p => h (c.times_of_z_pos M p ▸ mem_univ t)) h

theorem ae_mem_group (s : c.z = 0) (t) : ∀ᵐ x ∂c.measure M t, x ∈ c.group M t := by
  by_cases h : t ∈ c.times M
  · obtain ⟨ν, H, e⟩ := c.exists_measure_eq s h; exact e ▸ Measure.ae_smul_measure H.ae_mem _
  · simp [c.measure_of_notMem M h]

theorem map_add_measure (s : c.z = 0) (h : x ∈ c.group M t) : (c.measure M t).map (x + ·) = c.measure M t := by
  by_cases m : t ∈ c.times M
  · obtain ⟨ν, H, e⟩ := c.exists_measure_eq s m; exact e ▸ (MeasurePreserving.smul_measure ⟨by fun_prop, H.map_add x h⟩ _).map_eq
  · simp [c.measure_of_notMem M m]

theorem measure_zeroAtom (h : t ∈ c.times M) : (c.measure M t).real (zeroAtom n M) = 1 := by
  obtain k | ⟨_, b, k⟩ := c.sharp_or_blurred; swap
  · rw [k.measure_eq, Measure.real, SmoothedBallAction.measure_zeroAtom _ (smul_ne_zero (Real.exp_ne_zero _) k.q'_ne_zero), ENNReal.toReal_one]
  obtain ⟨ν, H, e⟩ := c.exists_measure_eq k.z_eq_zero h
  have := H.finite
  rw [e, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity), k.measure_zeroAtom M (c.atomic_radius h) (c.group_of_mem h ▸ H.ae_mem)]
  exact inv_mul_cancel₀ (ENNReal.toReal_pos ((c.lineless_group h).measure_ne_zero H.ae_mem H.pos (NeZero.ne _)) (isCompact_box ..).measure_ne_top).ne'

theorem measure_box (s : c.z = 0) (h : t ∈ c.times M) (M') : (c.measure M t).real (zeroAtom n M') = (c.measure M t).real (box 0 M') :=
  (c.beginsSharp s).measure_zeroAtom M' (c.atomic_radius h) (c.group_of_mem h ▸ c.ae_mem_group M s t)

variable {N} in
theorem hasSum_measure (s : c.z = 0) (h : t ∈ c.times M) (F : N.Fits f) (i : Integrable f (c.measure M t)) :
    HasSum ((N.image (c.group M t) : Set (N.Point n)).indicator fun x => f (N.point x)) ((∫ x, f x ∂c.measure M t) / (c.measure M t).real (box 0 N.mod)) ∧
      (c.measure M t).real (box 0 N.mod) ≠ 0 := by
  have z : (c.measure M t).real (box 0 N.mod) ≠ 0 := by
    obtain ⟨ν, H, e⟩ := c.exists_measure_eq s h
    have := H.finite
    have o := c.measure_zeroAtom M h
    rw [e, measureReal_ennreal_smul_apply] at o ⊢
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one o)
      (ENNReal.toReal_pos ((c.lineless_group h).measure_ne_zero H.ae_mem H.pos (NeZero.ne _)) (isCompact_box ..).measure_ne_top).ne'
  refine ⟨(((c.lineless_group h).hasSum (c.ae_mem_group M s t) F i).div_const _).congr_fun fun x => ?_, z⟩
  by_cases m : x ∈ N.image (c.group M t)
  · rw [indicator_of_mem m, Measure.real, measure_above (fun _ => c.map_add_measure M s) m]; exact (mul_div_cancel_left₀ _ z).symm
  · simp [m, Measure.real, measure_above_eq_zero (c.ae_mem_group M s t) m]

theorem hasSum_of_fits (s : c.z = 0) (h : t ∈ c.times N.mod) (F : N.Fits f) (i : Integrable f (c.measure N.mod t)) :
    HasSum (fun x : c.atoms N t => f (N.point x)) (∫ x, f x ∂c.measure N.mod t) := by
  have := (c.hasSum_measure _ s h F i).1
  rwa [← c.measure_box _ s h, c.measure_zeroAtom _ h, div_one, ← hasSum_subtype_iff_indicator] at this

theorem hasSum_mass (s : c.z = 0) (h : t ∈ c.times N.mod) (f : N.Fits φ) : HasSum (fun x : c.atoms N t => φ (N.point x)) (c.mass N.mod t φ) :=
  c.hasSum_of_fits N s h f (c.integrable ..)

theorem mass_eq_ball (h : t ∈ c.times N.mod) (f : N.Fits φ) : c.mass N.mod t φ = (c.ball N t).mass φ := by
  obtain k | ⟨_, b, k⟩ := c.sharp_or_blurred; swap
  · rw [k.ball_eq, BlurredBall.mass_frame _ f, mass_apply, k.measure_eq]
  have s := k.z_eq_zero
  rw [AtomicBall.IsSharp.mass_eq (c.ball_of_sharp N s t ▸ AtomicBall.isSharp_sharp _), c.points_ball N s h, (c.hasSum_mass N s h f).tsum_eq]

variable {N M} in
theorem fits_box (d : M ∣ N.mod) : N.Fits ((box 0 M).indicator (1 : (Fin n → 𝔸) → ℝ)) := by
  classical
  refine ⟨fun z => one_le_lattice (NeZero.ne _) (lattice_le_one (mem_of_indicator_ne_zero z).2), fun {x y} e m => ?_⟩
  have : x ∈ box 0 M ↔ y ∈ box 0 M := and_congr (by rw [e]) (by simpa using add_mem_cancel_left (y := finite y) (lattice_le_of_dvd d m))
  simp [indicator_apply, this]

theorem green_eq_zero_of_lt {K : Set (Fin n → 𝔸)} (k : IsCompact K) (h : ∀ s < b, c.fwd.green a s K = 0) : c.fwd.green a b K = 0 := by
  obtain l | l := le_or_gt b a
  · simp [c.fwd.eq_zero l]
  obtain ⟨β, B⟩ := exists_bump k isOpen_univ (subset_univ _)
  have := ENNReal.tendsto_ofReal (((c.continuous_upto β).tendsto b).const_sub (c.upto b β))
  rw [sub_self, ENNReal.ofReal_zero] at this
  refine le_zero_iff.1 (ge_of_tendsto (this.mono_left nhdsWithin_le_nhds) (mem_of_superset (Ioo_mem_nhdsLT l) fun s m => ?_))
  rw [mem_ofPred, ← c.fwd.add m.1.le m.2.le, Measure.add_apply, h s m.2, zero_add, c.upto_sub m.2.le]; exact B.measure_le (c.fwd.integrable ..)

variable {c N} in
theorem Radii.BeginsSharp.above_le (h : c.fwd.BeginsSharp) (B : c.Atomic b) (x : N.Point n) : c.fwd.green a b (above N x) ≤ c.fwd.green a b (box 0 N.mod) := by
  obtain l | l := le_total b a
  · simp [c.fwd.eq_zero l]
  by_cases m : x ∈ N.image (c.fwd.stab b); swap
  · simp [measure_above_eq_zero (h.ae_mem B a) m]
  obtain ⟨e, g⟩ := Real.exists_isGLB (s := {s | a ≤ s ∧ x ∈ N.image (c.fwd.stab s)}) ⟨b, l, m⟩ ⟨a, fun _ => And.left⟩
  have le := g.1 ⟨l, m⟩
  have i : x ∈ N.image (c.fwd.stab e) := Window.image_mono (fun _ m => c.mem_stab_of_forall_gt fun r l => AddSubgroup.mem_iInf.1 m ⟨r, l⟩) <|
    mem_image_iInf (H := fun r : Ioi e => c.fwd.stab r) (fun _ _ l => c.stab_mono l) (fun _ => c.isClosed_stab _) fun r =>
      have ⟨s, m, l⟩ := (isGLB_lt_iff g).1 r.2; Window.image_mono (c.stab_mono l.le) m.2
  rw [← c.fwd.add (g.2 fun _ => And.left) le, Measure.add_apply, Measure.add_apply, measure_above (H := c.fwd.stab e) (fun _ m => m e b le_rfl) i,
    c.green_eq_zero_of_lt (isCompact_above x) fun s l => (le_total s a).elim (fun k => by simp [c.fwd.eq_zero k]) fun k =>
      measure_above_eq_zero (h.ae_mem (B.mono (l.le.trans le)) a) fun m => (g.1 ⟨k, m⟩).not_gt l]
  simp

def Regular (l : Filter ℝ) (s : ℝ) : Prop := ∀ (M : ℕ) [NeZero M] (φ),
  Tendsto (fun r => (c.upto r φ - c.upto s φ) / (c.time M r - c.time M s)) l (𝓝 (c.mass M (c.time M s) φ))

variable {c}

theorem Radii.BeginsSharp.regular (h : c.fwd.BeginsSharp) (S : c.Atomic s) {l : Filter ℝ} (le : l ≤ 𝓝[≠] s)
    (old : ∀ (N : Window), ∀ x ∈ N.image (c.fwd.stab s), ∀ᶠ r in l, x ∈ N.image (c.fwd.stab r)) : c.Regular l s := fun M _ φ => by
  obtain ⟨N, F, d⟩ := exists_fits φ M
  obtain ⟨b, sb, B⟩ := S.exists_gt
  obtain ⟨e, be, E⟩ := B.exists_gt
  have top : Tendsto (max s ·) l (𝓝 s) := ((continuous_const.max continuous_id).tendsto' s s (max_self s)).mono_left (le.trans nhdsWithin_le_nhds)
  have near : ∀ᶠ r in l, min s r < max s r ∧ max s r ≤ b :=
    (Eventually.mono (le self_mem_nhdsWithin) fun r z => min_lt_max.2 (Ne.symm z)).and (top.eventually (eventually_le_nhds sb))
  have pos {a b} (B : c.Atomic b) (l : a < b) : 0 < (c.fwd.green a b).real (box 0 N.mod) :=
    ENNReal.toReal_pos (h.box_ne_zero B l (NeZero.ne _)) (isCompact_box ..).measure_ne_top
  have key {f} (F : N.Fits f) (i : ∀ ν, Integrates ν → Integrable f ν) :
      Tendsto (fun r => (∫ x, f x ∂c.fwd.green (min s r) (max s r)) / (c.fwd.green (min s r) (max s r)).real (box 0 N.mod)) l
        (𝓝 ((∫ x, f x ∂c.measure M (c.time M s)) / (c.measure M (c.time M s)).real (box 0 N.mod))) := by
    have sum {a b} (B : c.Atomic b) := (B.lineless.hasSum (h.ae_mem B a) F (i _ (c.fwd.integrates a b))).div_const ((c.fwd.green a b).real (box 0 N.mod))
    have inn {a b x} (B : c.Atomic b) (l : a < b) (m : x ∈ N.image (c.fwd.stab a)) :
        (c.fwd.green a b).real (above N x) * f (N.point x) / (c.fwd.green a b).real (box 0 N.mod) = f (N.point x) := by
      rw [Measure.real, measure_above (H := c.fwd.stab a) (fun _ m => m a b le_rfl) m]; exact mul_div_cancel_left₀ _ (pos B l).ne'
    rw [← (c.hasSum_measure M h.z_eq_zero (S.time_mem M) F (i _ (c.integrable _ _))).1.tsum_eq, S.group_time M]
    refine (tendsto_tsum_of_dominated_convergence (sum (a := b) E).summable.norm (fun x => tendsto_const_nhds.congr' ?_) (near.mono fun r k x => ?_)).congr'
      (near.mono fun r k => (sum (B.mono k.2)).tsum_eq)
    · by_cases m : x ∈ N.image (c.fwd.stab s)
      · filter_upwards [near, old N x m] with r k o
        rw [indicator_of_mem m, inn (B.mono k.2) k.1 (min_rec' (fun a => x ∈ N.image (c.fwd.stab a)) m o)]
      obtain ⟨a, o⟩ := not_forall.1 fun k => m <| Window.image_mono (fun _ m => c.mem_stab_of_forall_gt fun r l => AddSubgroup.mem_iInf.1 m ⟨r, l⟩) <|
        mem_image_iInf (H := fun r : Ioi s => c.fwd.stab r) (fun _ _ l => c.stab_mono l) (fun _ => c.isClosed_stab _) k
      filter_upwards [near, top.eventually (eventually_le_nhds a.2)] with r k g
      simp [m, Measure.real, measure_above_eq_zero (h.ae_mem (B.mono k.2) (min s r)) fun i => o (Window.image_mono (c.stab_mono g) i)]
    by_cases m : x ∈ N.image (c.fwd.stab (max s r)); swap
    · rw [Measure.real, measure_above_eq_zero (h.ae_mem (B.mono k.2) _) m, ENNReal.toReal_zero, zero_mul, zero_div, norm_zero]; positivity
    rw [inn E be (Window.image_mono (c.stab_mono k.2) m), mul_div_right_comm, norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ (ENNReal.toReal_mono (isCompact_box ..).measure_ne_top (h.above_le (B.mono k.2) x)) (by positivity))
  have z := (c.hasSum_measure M h.z_eq_zero (S.time_mem M) F (c.integrable ..)).2
  have k := isCompact_box (ι := Fin n) 0 M
  have one := key (fits_box d) fun ν i => have := i.finite; (integrableOn_const k.measure_ne_top).integrable_indicator k.measurableSet
  simp only [integral_indicator_one k.measurableSet] at one
  rw [← c.measure_box M h.z_eq_zero (S.time_mem M), c.measure_zeroAtom M (S.time_mem M)] at one
  have := (key F fun _ i => i φ).div one (one_div_ne_zero z)
  rw [div_div_div_cancel_right₀ z, div_one] at this
  refine this.congr' (near.mono fun r k => ?_)
  rw [Pi.div_apply, div_div_div_cancel_right₀ (pos (B.mono k.2) k.1).ne', ← c.upto_sub k.1.le, ← h.time_sub M (B.mono k.2) k.1.le]
  obtain g | g := le_total s r
  · simp [g]
  · rw [← neg_div_neg_eq]; simp [g]

theorem IsSmoothedChain.regular {b : BlurredBall n j} (k : c.IsSmoothedChain b) (S : c.Atomic s) : c.Regular (𝓝[≠] s) s := fun M _ φ => by
  obtain ⟨ρ, h⟩ := k.2
  have := (hasDerivAt_iff_tendsto_slope.1 ((SmoothedBallAction.continuous_div b φ c.z).integral_hasStrictDerivAt (c.time M s) (c.time M s)).hasDerivAt).comp <|
    tendsto_nhdsWithin_iff.2 ⟨((c.timed M).continuousAt S).tendsto.mono_left (nhdsWithin_le_nhds (s := {s}ᶜ)),
      eventually_nhdsWithin_iff.2 (S.eventually.mono fun r R z => (c.timed M).mono.injOn.ne R S z)⟩
  rw [mass_apply, k.measure_eq]
  refine this.congr' (eventually_nhdsWithin_of_eventually_nhds (S.eventually.mono fun r R => ?_))
  obtain ⟨r, rfl⟩ := h.atomic_iff.1 R
  obtain ⟨s, rfl⟩ := h.atomic_iff.1 S
  simp [slope_def_field, h.time_eq, h.upto_sub]

theorem Atomic.regular (S : c.Atomic s) : c.Regular (𝓝[>] s) s := c.sharp_or_blurred.elim
  (fun h => h.regular S (nhdsGT_le_nhdsNE s) fun _ _ m => eventually_mem_nhdsWithin.mono fun _ l => Window.image_mono (c.stab_mono (le_of_lt l)) m)
  fun ⟨_, _, h⟩ M _ φ => (h.regular S M φ).mono_left (nhdsGT_le_nhdsNE s)

instance : Countable Window := Function.Injective.countable (f := fun N : Window => (N.den, N.mod, N.size)) fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ => by simp

variable (c) in
theorem countable_not_regular : {s | c.Atomic s ∧ ¬c.Regular (𝓝[≠] s) s}.Countable := by
  obtain h | ⟨_, _, h⟩ := c.sharp_or_blurred; swap
  · exact countable_empty.mono fun s k => k.2 (h.regular k.1)
  refine (countable_iUnion fun N : Window => countable_iUnion fun r : {r : ℚ // c.Atomic r} => (r.2.lineless.countable N).biUnion fun x _ =>
    Subsingleton.countable (s := {s | IsLeast {a | x ∈ N.image (c.fwd.stab a)} s}) fun _ a _ => a.unique).mono fun s ⟨S, k⟩ => by_contra fun no => ?_
  refine k (h.regular S le_rfl fun N x m => by_contra fun far => no ?_)
  obtain ⟨b, l, B⟩ := S.exists_gt
  obtain ⟨r, l, g⟩ := exists_rat_btwn l
  exact mem_iUnion₂.2 ⟨N, ⟨r, B.mono g.le⟩, mem_iUnion₂.2 ⟨x, Window.image_mono (c.stab_mono l.le) m, m, fun a i => le_of_not_gt fun l =>
    far (eventually_nhdsWithin_of_eventually_nhds ((eventually_ge_nhds l).mono fun _ g => Window.image_mono (c.stab_mono g) i))⟩⟩

end Grand.Chain
