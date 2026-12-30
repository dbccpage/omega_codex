import Gln.GaussianModel.AllRanks.Chain.SmoothedChainTime

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Set

variable {n j : ℕ} (c : Chain n) {φ : Test (Fin n) ℝ} {d : ℕ} {s t : ℝ} {x : Fin n → 𝔸}

def times (M : ℕ) : Set ℝ := c.time M '' {s | c.Atomic s}

def radius (M : ℕ) : ℝ → ℝ := Function.invFunOn (c.time M) {s | c.Atomic s}

open Classical in
def group (M : ℕ) (t : ℝ) : AddSubgroup (Fin n → 𝔸) := if t ∈ c.times M then c.fwd.stab (c.radius M t) else c.core

def atoms (N : Window) (t : ℝ) : AddSubgroup (N.Point n) := N.image (c.group N.mod t)

open Classical in
def ball (N : Window) (t : ℝ) : AtomicBall n N :=
  if h : ∃ j, ∃ b : BlurredBall n j, c.IsSmoothedChain b then ((h.choose_spec.choose.flow (t / c.z)).frame N).ball else .sharp (c.atoms N t)

theorem atomic_radius {M} (h : t ∈ c.times M) : c.Atomic (c.radius M t) := Function.invFunOn_mem h

theorem time_radius {M} (h : t ∈ c.times M) : c.time M (c.radius M t) = t := Function.invFunOn_eq h

theorem exists_time {M} (h : t ∈ c.times M) : ∃ s, c.Atomic s ∧ c.time M s = t := h

variable {c} in
theorem Atomic.time_mem (h : c.Atomic s) (M) : c.time M s ∈ c.times M := ⟨s, h, rfl⟩

variable (N : Window) (M : ℕ) [NeZero M]

variable {c} in
theorem Atomic.radius_time (h : c.Atomic s) : c.radius M (c.time M s) = s := (c.timed M).mono.injOn.leftInvOn_invFunOn h

variable {c} in
theorem Atomic.group_time (h : c.Atomic s) : c.group M (c.time M s) = c.fwd.stab s := by rw [group, ite_eq_left (h.time_mem M), h.radius_time M]

theorem tendsto_time : Tendsto (c.time M) atBot atBot := by
  simpa using (c.timed M).tendsto.add_atBot (c.tendsto_upto_atBot_atBot (φ := origin n) (by simp))

theorem isLowerSet_times : IsLowerSet (c.times M) := fun _ t l h => by
  obtain ⟨s, S, rfl⟩ := c.exists_time h
  obtain ⟨a, g, k⟩ := ((eventually_le_atBot s).and ((c.tendsto_time M).eventually_le_atBot t)).exists
  obtain ⟨r, m, e⟩ := intermediate_value_Icc g (fun r m => ((c.timed M).continuousAt (S.mono m.2)).continuousWithinAt) ⟨k, l⟩
  exact ⟨r, S.mono m.2, e⟩

theorem isOpen_times : IsOpen (c.times M) := isOpen_iff_mem_nhds.2 fun _ h => by
  obtain ⟨s, S, rfl⟩ := c.exists_time h
  obtain ⟨b, l, B⟩ := S.exists_gt
  exact (eventually_le_nhds ((c.timed M).mono S B l)).mono fun _ g => c.isLowerSet_times M g (B.time_mem M)

theorem nonempty_times : (c.times M).Nonempty := c.exists_atomic.elim fun _ h => ⟨_, h.time_mem M⟩

theorem eventually_mem_times : ∀ᶠ t in atBot, t ∈ c.times M :=
  have ⟨t, h⟩ := c.nonempty_times M; (eventually_le_atBot t).mono fun _ l => c.isLowerSet_times M l h

theorem strictMonoOn_radius : StrictMonoOn (c.radius M) (c.times M) := fun _ a _ b l =>
  ((c.timed M).mono.lt_iff_lt (c.atomic_radius a) (c.atomic_radius b)).1 (by rwa [c.time_radius a, c.time_radius b])

theorem continuousAt_radius (h : t ∈ c.times M) : ContinuousAt (c.radius M) t :=
  (c.strictMonoOn_radius M).continuousAt_of_image_mem_nhds ((c.isOpen_times M).mem_nhds h) <|
    (c.atomic_radius h).eventually.mono fun _ S => ⟨_, S.time_mem M, S.radius_time M⟩

theorem tendsto_radius : Tendsto (c.radius M) atBot atBot := tendsto_atBot.2 fun s => by
  obtain ⟨a, A⟩ := c.exists_atomic
  have S := A.mono (min_le_right s a)
  filter_upwards [c.eventually_mem_times M, eventually_le_atBot (c.time M (min s a))] with t m l
  exact ((c.strictMonoOn_radius M).monotoneOn m (S.time_mem M) l).trans ((S.radius_time M).trans_le inf_le_left)

theorem times_of_z_pos (h : 0 < c.z) : c.times M = univ :=
  have ⟨_, _, _, _, h⟩ := c.exists_isBlurred h; eq_univ_of_forall fun t => ⟨_, h.atomic_iff.2 ⟨t, rfl⟩, h.time_eq M t⟩

variable {c} in
theorem IsSmoothedChain.ball_eq {b : BlurredBall n j} (h : c.IsSmoothedChain b) (N t) : c.ball N t = ((b.flow (t / c.z)).frame N).ball :=
  have e : ∃ j, ∃ b : BlurredBall n j, c.IsSmoothedChain b := ⟨j, b, h⟩
  (dite_eq_left e).trans (SmoothedBallAction.frame_eq (e.choose_spec.choose_spec.flow_measure_eq h t) N)

theorem group_of_mem {M} (h : t ∈ c.times M) : c.group M t = c.fwd.stab (c.radius M t) := ite_eq_left h

theorem group_of_notMem (h : t ∉ c.times M) : c.group M t = c.core := ite_eq_right h

theorem group_le_core (t) : c.group M t ≤ c.core := by unfold group; split_ifs with h; exacts [(c.atomic_radius h).stab_le_core, le_rfl]

theorem isClosed_group (t) : IsClosed (c.group M t : Set (Fin n → 𝔸)) := by unfold group; split_ifs; exacts [c.isClosed_stab _, c.isClosed_core]

theorem group_mono : Monotone (c.group M) := fun t r l => by
  by_cases h : r ∈ c.times M; swap
  · exact c.group_of_notMem M h ▸ c.group_le_core M t
  have k := c.isLowerSet_times M l h
  rw [c.group_of_mem h, c.group_of_mem k]; exact c.stab_mono ((c.strictMonoOn_radius M).monotoneOn k h l)

theorem atoms_mono : Monotone (c.atoms N) := Window.image_mono.comp (c.group_mono _)

theorem mem_group_of_forall_gt (h : ∀ t' > t, x ∈ c.group M t') : x ∈ c.group M t := by
  by_cases m : t ∈ c.times M; swap
  · exact c.group_of_notMem M m ▸ c.group_le_core M _ (h _ (lt_add_one t))
  obtain ⟨s, S, rfl⟩ := c.exists_time m
  refine S.group_time M ▸ c.mem_stab_of_forall_gt fun a l => ?_
  obtain ⟨b, g, B, l⟩ := (S.eventually.and (eventually_le_nhds l)).exists_gt
  exact c.stab_mono l (B.group_time M ▸ h _ ((c.timed M).mono S B g))

theorem mem_atoms_of_forall_gt {x} (h : ∀ t' > t, x ∈ c.atoms N t') : x ∈ c.atoms N t :=
  Window.image_mono (fun _ m => c.mem_group_of_forall_gt _ fun r l => AddSubgroup.mem_iInf.1 m ⟨r, l⟩)
    (mem_image_iInf (H := fun r : Ioi t => c.group N.mod r) (fun _ _ l => c.group_mono _ l) (fun _ => c.isClosed_group _ _) fun r => h r r.2)

theorem isClosed_atoms (t) : IsClosed (c.atoms N t : Set (N.Point n)) := isClosed_image N (c.isClosed_group _ t)

theorem lineless_group {M} (h : t ∈ c.times M) : IsClosedWithoutLine (c.group M t) := c.group_of_mem h ▸ (c.atomic_radius h).lineless

theorem ball_of_sharp (s : c.z = 0) (t) : c.ball N t = .sharp (c.atoms N t) := dite_eq_right fun ⟨_, _, b⟩ => b.z_pos.ne' s

theorem finite_atoms (_s : c.z = 0) (h : t ∈ c.times N.mod) (R : ℝ) : {x | x ∈ c.atoms N t ∧ ‖x.1‖ ≤ R}.Finite := (c.lineless_group h).finite_image N R

theorem points_ball (s : c.z = 0) (h : t ∈ c.times N.mod) : (c.ball N t).points = c.atoms N t := by
  rw [c.ball_of_sharp N s, AtomicBall.points_sharp (c.finite_atoms N s h)]

theorem eventually_atoms (_s : c.z = 0) (R : ℝ) : ∀ᶠ t in atBot, ∀ x ∈ c.atoms N t, ‖x.1‖ ≤ R → x = 0 := by
  filter_upwards [c.eventually_mem_times N.mod, (c.tendsto_radius N.mod).eventually
    (c.eventually_mem_box (isCompact_box R (N.den : ℚ)⁻¹) (NeZero.ne (N.mod : ℚ)))] with t h k x ⟨y, i, m⟩ l
  have : x.1 = 0 ∧ y ∈ lattice (Fin n) N.mod := (mem_box_zero (u := vec x.1 y)).1 (k (vec x.1 y) ((c.group_of_mem h).le m) ⟨l, i.mem⟩)
  exact Prod.ext this.1 (i.unique (b := 0) (Window.inCell_zero.2 this.2))

theorem dense_iUnion_group (s : c.z = 0) (h : c.times M = univ) : Dense (⋃ t, (c.group M t : Set (Fin n → 𝔸))) := by
  have k := c.beginsSharp s
  have all (e) : c.Atomic e := by_contra fun no => by
    obtain ⟨a, A⟩ := c.exists_atomic
    obtain ⟨b, B, E⟩ := c.exists_time (h.ge (mem_univ (c.time M a + (c.fwd.green a e).real (box 0 M) + 1)))
    have p : 0 ≤ (c.fwd.green a e).real (box 0 M) := measureReal_nonneg
    have : (c.fwd.green a b).real (box 0 M) ≤ (c.fwd.green a e).real (box 0 M) :=
      ENNReal.toReal_mono (isCompact_box ..).measure_ne_top (c.fwd.green_mono le_rfl (B.lt no).le _)
    linarith [k.time_sub M B (((c.timed M).mono.le_iff_le A B).1 (by linarith))]
  refine dense_iff_inter_open.2 fun U o ⟨u, m⟩ => by_contra fun no => ?_
  obtain ⟨β, B⟩ := exists_bump_at (o.mem_nhds m)
  have p := β.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) B.5 B.1 (x := u) (by simp [B.3 rfl])
  obtain ⟨b, l, g⟩ := ((eventually_ge_atTop 0).and ((c.tendsto_upto_atTop_atTop p).eventually_gt_atTop (c.upto 0 β))).exists
  exact (sub_pos.2 g).ne' <| (c.upto_sub l β).trans <| integral_eq_zero_of_ae <| (k.ae_mem (all b) 0).mono fun x m =>
    B.4 fun i => no ⟨x, i, mem_iUnion.2 ⟨c.time M b, ((all b).group_time M).ge m⟩⟩

theorem inv_smul_mem_group (s : c.z = 0) (hd : ¬c.leg ∣ d) (h : x ∈ c.group M t) : (d : ℚ)⁻¹ • x ∈ c.group M t := by
  unfold group at h ⊢; split_ifs at h ⊢ with m; exacts [(c.beginsSharp s).inv_smul_mem hd (c.atomic_radius m) h, c.smul_mem_core _ h]

theorem isLocal_of_mem_group (s : c.z = 0) (h : t ∈ c.times M) (hx : x ∈ c.group M t) (r : real x = 0) : IsLocal c.leg (finite x) :=
  (c.beginsSharp s).isLocal (c.atomic_radius h) (c.group_of_mem h ▸ hx) r

theorem exists_leg_pow_smul (s : c.z = 0) (h : t ∈ c.times N.mod) {x} (hx : x ∈ c.atoms N t) (r : x.1 = 0) : ∃ k : ℕ, c.leg ^ k • x = 0 := by
  obtain ⟨y, i, m⟩ := hx
  obtain ⟨k, l⟩ := isLocal_iff.1 (c.isLocal_of_mem_group _ s h m r) N.mod (NeZero.ne _)
  have := i.zsmul (c.leg ^ k : ℕ)
  rw [natCast_zsmul, natCast_zsmul] at this
  exact ⟨k, Prod.ext (by simp [r]) (this.unique (Window.inCell_zero.2 l))⟩

theorem exists_smul_eq (s : c.z = 0) (hd : ¬c.leg ∣ d) (dv : d ∣ N.size) {x} (hx : x ∈ c.atoms N t) (h : ∃ a, d • a = x.2) :
    ∃ y ∈ c.atoms N t, d • y = x := exists_smul_eq_of_mem_image (fun _ => c.inv_smul_mem_group _ s hd) dv hx h

end Grand.Chain
