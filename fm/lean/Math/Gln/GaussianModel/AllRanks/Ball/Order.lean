import Gln.GaussianModel.AllRanks.Ball.GapRadii

noncomputable section
namespace Grand.Ball
open Filter Topology Set

variable {X : Type*} [Space X] {r s t : ℝ} {σ ω ω' : Meas X} {e f : Idem X}

theorem Good.trans (a : Good (σ - ω)) (b : Good (ω - ω')) : Good (σ - ω') := by simpa using a.add b

theorem Jump.side (J : Jump X) (e) : e ≤ J.lo ∨ J.hi ≤ e := (le_or_gt e J.lo).imp_right J.cov.ge_of_gt

theorem Jump.total (J K : Jump X) : J = K ∨ J.hi ≤ K.lo ∨ K.hi ≤ J.lo := (J.side K.lo).elim (fun a => (K.side J.lo).elim
  (fun b => .inl (Jump.ext (b.antisymm a) (J.cov.unique_right (b.antisymm a ▸ K.cov)))) (.inr ∘ .inr)) (.inr ∘ .inl)

inductive IsRad : Meas X → Prop
  | ball {e : Idem X} : e ≠ ⊥ → e ≠ ⊤ → IsRad (dirac e.1)
  | gauss (J : Jump X) {t : ℝ} : 0 < t → IsRad (J.gauss t)

variable (X) in
theorem exists_isRad : ∃ ω : Meas X, IsRad ω := by
  by_cases c : (⊥ : Idem X) ⋖ ⊤
  · exact ⟨_, .gauss ⟨_, _, c⟩ one_pos⟩
  · obtain ⟨e, a, b⟩ := (not_covBy_iff bot_lt_top).1 c; exact ⟨_, .ball a.ne' b.ne⟩

def base : Meas X := (exists_isRad X).choose
theorem isRad_base : IsRad (base : Meas X) := (exists_isRad X).choose_spec
def time (ω : Meas X) : ℝ := len (base - ω)
theorem len_sub (ω ω' : Meas X) : len (ω - ω') = time ω' - time ω := by simp [time]

namespace IsRad
variable (k : IsRad ω)
include k

theorem pos : Pos ω := by cases k; exacts [pos_dirac _, Jump.gauss_pos ..]
theorem one : ω 1 = 1 := by cases k <;> simp
theorem norm_le : ‖ω‖ ≤ 1 := k.pos.norm_le.trans_eq k.one
theorem even : rev ω = ω := by rcases k with @⟨e, -, -⟩ | ⟨J, p⟩; exacts [congrArg dirac e.2.neg, J.rev_gauss p]
theorem tame : Tame ω := by rcases k with ⟨a, -⟩ | ⟨J, p⟩; exacts [tame_ball a, J.tame_gauss p]

theorem push (c : ℚˣ) : IsRad (push c ω) := by
  rcases k with @⟨e, a, b⟩ | ⟨J, p⟩
  · exact .ball (e := Idem.act c e) (by simpa) (by simpa)
  · exact J.push_gauss p c ▸ .gauss J (mul_pos (sq_pos_of_ne_zero (by simp)) p)

theorem total (k' : IsRad ω') : Good (ω - ω') ∨ Good (ω' - ω) := by
  have lo {e : Idem X} {J : Jump X} {t} (a : e ≠ ⊥) (p : 0 < t) (l : e ≤ J.lo) := (good_ball a l J.cov.lt.ne_top).trans (J.good_lo (ne_bot_of_le_ne_bot a l) p)
  have hi {e : Idem X} {J : Jump X} {t} (a : e ≠ ⊤) (p : 0 < t) (l : J.hi ≤ e) := (J.good_hi (ne_top_of_le_ne_top a l) p).trans (good_ball J.cov.lt.ne_bot l a)
  rcases k with @⟨e, a, b⟩ | ⟨J, p⟩ <;> rcases k' with @⟨f, c, d⟩ | ⟨K, q⟩
  · exact (le_total e f).imp (good_ball a · d) (good_ball c · b)
  · exact (K.side e).imp (lo a q) (hi b q)
  · exact (J.side f).symm.imp (hi d p) (lo c p)
  obtain rfl | l | l := J.total K
  · exact J.gauss_total p q
  · exact .inl ((hi K.cov.lt.ne_top p l).trans (K.good_lo (J.cov.lt.trans_le l).ne_bot q))
  · exact .inr ((hi J.cov.lt.ne_top q l).trans (J.good_lo (K.cov.lt.trans_le l).ne_bot p))

theorem linked (k' : IsRad ω') : ω - ω' ∈ Linked X := (k.total k').elim Good.linked fun g => by simpa using neg_mem g.linked

theorem good (k' : IsRad ω') (l : time ω ≤ time ω') : Good (ω - ω') := (k.total k').elim id fun g => by
  rw [sub_eq_zero.1 (g.eq_zero (by rwa [len_sub, sub_nonpos])), sub_self]; exact .zero

theorem eq (k' : IsRad ω') (e : time ω = time ω') : ω = ω' := sub_eq_zero.1 ((k.good k' e.le).eq_zero (by rw [len_sub, e, sub_self]))

end IsRad

theorem Good.time_le (g : Good (ω - ω')) : time ω ≤ time ω' := sub_nonneg.1 (len_sub ω ω' ▸ g.len_nonneg)

theorem exists_jump_bot : (∃ J : Jump X, J.lo = ⊥) ∨ ∃ᶠ e in 𝓝 (⊥ : Idem X), e ≠ ⊥ := or_iff_not_imp_right.2 fun n => by
  obtain ⟨e, a, b⟩ := (isOpen_iff_mem_nhds (s := {(⊥ : Idem X)}).2 (by simpa using! n)).isClosed_compl.isCompact.exists_isLeast ⟨⊤, top_ne_bot⟩
  exact ⟨⟨⊥, e, Ne.bot_lt a, fun _ l => (b l.ne').not_gt⟩, rfl⟩

theorem exists_jump_top : (∃ J : Jump X, J.hi = ⊤) ∨ ∃ᶠ e in 𝓝 (⊤ : Idem X), e ≠ ⊤ := or_iff_not_imp_right.2 fun n => by
  obtain ⟨e, a, b⟩ := (isOpen_iff_mem_nhds (s := {(⊤ : Idem X)}).2 (by simpa using! n)).isClosed_compl.isCompact.exists_isGreatest ⟨⊥, bot_ne_top⟩
  exact ⟨⟨e, ⊤, Ne.lt_top a, fun _ l k => (b k.ne).not_gt l⟩, rfl⟩

theorem exists_isRad_lt {χ : C(X, ℝ)} (l : χ far < t) : ∃ ω, IsRad ω ∧ ω χ < t := by
  obtain ⟨J, e⟩ | k := exists_jump_top (X := X)
  · obtain ⟨s, a, b⟩ := ((eventually_gt_atTop 0).and ((J.weakly_hi χ).eventually_lt_const (u := t) (by rwa [e]))).exists
    exact ⟨_, .gauss J a, b⟩
  · obtain ⟨e, a, b, c⟩ := (k.and_eventually ((eventually_ne_nhds top_ne_bot).and (((χ.2.comp continuous_subtype_val).tendsto (⊤ : Idem X)).eventually_lt_const l))).exists
    exact ⟨_, .ball b a, c⟩

theorem ne_of_linked (k : base - dirac e.1 ∈ Linked X) : e ≠ ⊥ ∧ e ≠ ⊤ := by
  have all {ω} (r : IsRad ω) : dirac e.1 - ω ∈ Linked X := by simpa using sub_mem (isRad_base.linked r) k
  constructor <;> rintro rfl
  · obtain ⟨χ, z, n⟩ := not_linked_zero (X := X)
    obtain ⟨ω, r, l⟩ := exists_isRad_lt (z.trans_lt one_pos)
    exact n ω r.pos l (all r)
  have eq {ω : Meas X} (r : IsRad ω) := eq_far_of_linked r.pos r.one (all r)
  obtain ⟨_, ⟨a, b⟩ | ⟨J, p⟩⟩ := exists_isRad X
  · exact b (Subtype.ext (eq_of_forall (DFunLike.congr_fun (eq (.ball a b)))))
  · exact J.gauss_ne one_pos one_lt_two ((eq (.gauss J one_pos)).trans (eq (.gauss J two_pos)).symm)

theorem time_cluster {ι : Type*} {l : Filter ι} {S : ι → Meas X} (w : Weakly S l σ) (f : ∃ᶠ i in l, IsRad (S i) ∧ time (S i) ∈ Icc s t) :
    base - σ ∈ Linked X ∧ time σ ∈ Icc s t :=
  (linked_cluster (S := fun i => base - S i) (I := {i | IsRad (S i)}) (fun _ => isRad_base.linked) (fun _ a _ b => by simpa using IsRad.total b a)
    (fun h => (w h).const_sub _) f).imp_right And.left

open Classical in
def level (e : Idem X) : EReal := if e = ⊥ then ⊥ else if e = ⊤ then ⊤ else time (dirac e.1)

@[simp] theorem level_bot : level (⊥ : Idem X) = ⊥ := by simp [level]
@[simp] theorem level_top : level (⊤ : Idem X) = ⊤ := by simp [level]
theorem level_eq (a : e ≠ ⊥) (b : e ≠ ⊤) : level e = time (dirac e.1) := by simp [level, a, b]

theorem level_mem : level e ∈ Icc (s : EReal) t ↔ (e ≠ ⊥ ∧ e ≠ ⊤) ∧ time (dirac e.1) ∈ Icc s t := by unfold level; split_ifs <;> simp [*]

theorem level_mono : StrictMono (level (X := X)) := fun e f l => by
  obtain rfl | a := eq_or_ne e ⊥ <;> obtain rfl | b := eq_or_ne f ⊤
  · simp
  · simp [level_eq l.ne' b]
  · simp [level_eq a l.ne]
  rw [level_eq a l.ne_top, level_eq l.ne_bot b, EReal.coe_lt_coe_iff]
  exact (good_ball a l.le b).time_le.lt_of_ne fun k => l.ne (Subtype.ext (eq_of_forall (DFunLike.congr_fun ((IsRad.ball a l.ne_top).eq (.ball l.ne_bot b) k))))

theorem level_cluster {ι : Type*} {l : Filter ι} {S : ι → Meas X} (w : Weakly S l (dirac e.1)) (f : ∃ᶠ i in l, IsRad (S i) ∧ time (S i) ∈ Icc s t) :
    level e ∈ Icc (s : EReal) t := level_mem.2 ((time_cluster w f).imp_left ne_of_linked)

theorem isCompact_level (s t : ℝ) : IsCompact {e : Idem X | level e ∈ Icc (s : EReal) t} := IsClosed.isCompact <| isClosed_iff_frequently.2 fun e k =>
  level_cluster (S := fun e : Idem X => dirac e.1) (fun h => (h.2.comp continuous_subtype_val).tendsto e) (k.mono fun _ m => (level_mem.1 m).imp_left fun n => .ball n.1 n.2)

variable (X) in
theorem exists_level (r : ℝ) : (∃ e : Idem X, level e = r) ∨ ∃ J : Jump X, level J.lo < r ∧ r < level J.hi := or_iff_not_imp_left.2 fun n => by
  obtain ⟨e, a, b⟩ : ∃ e : Idem X, level e ≤ r ∧ ∀ f, level f ≤ r → f ≤ e := by
    by_cases! k : ∀ f : Idem X, level f ≤ r → f ≤ ⊥
    · exact ⟨⊥, by simp, k⟩
    obtain ⟨f, a, b⟩ := k
    obtain ⟨e, m, g⟩ := (isCompact_level _ r).exists_isGreatest ⟨f, (level_eq b.ne' (by rintro rfl; simp at a)).ge, a⟩
    exact ⟨e, m.2, fun f l => (le_total f e).elim id fun k => g ⟨m.1.trans (level_mono.monotone k), l⟩⟩
  obtain ⟨f, c, d⟩ : ∃ e : Idem X, r ≤ level e ∧ ∀ f, r ≤ level f → e ≤ f := by
    by_cases! k : ∀ f : Idem X, r ≤ level f → ⊤ ≤ f
    · exact ⟨⊤, by simp, k⟩
    obtain ⟨f, a, b⟩ := k
    obtain ⟨e, m, g⟩ := (isCompact_level r _).exists_isLeast ⟨f, a, (level_eq (by rintro rfl; simp at a) b.ne).le⟩
    exact ⟨e, m.1, fun f l => (le_total e f).elim id fun k => g ⟨l, (level_mono.monotone k).trans m.2⟩⟩
  have a := a.lt_of_ne fun k => n ⟨e, k⟩
  exact ⟨⟨e, f, level_mono.lt_iff_lt.1 (a.trans_le c), fun g l k => (le_total (level g) r).elim (l.not_ge ∘ b g) (k.not_ge ∘ d g)⟩, a, c.lt_of_ne' fun k => n ⟨f, k⟩⟩

namespace Jump
variable (J : Jump X)

def τ (t : ℝ) : ℝ := time (J.gauss t)

theorem τ_mono : StrictMonoOn J.τ (Ioi 0) := fun _ a _ b l => (J.good_gauss a l.le).time_le.lt_of_ne fun e => J.gauss_ne a l ((IsRad.gauss J a).eq (.gauss J b) e)

theorem lo_lt (p : 0 < t) : level J.lo < J.τ t := (eq_or_ne J.lo ⊥).elim (by simp [·]) fun n => (level_eq n J.cov.lt.ne_top).trans_lt <|
  EReal.coe_lt_coe ((J.good_lo n (half_pos p)).time_le.trans_lt (J.τ_mono (half_pos p) p (half_lt_self p)))

theorem lt_hi (p : 0 < t) : J.τ t < level J.hi := (eq_or_ne J.hi ⊤).elim (by simp [·]) fun n => level_eq J.cov.lt.ne_bot n ▸
  EReal.coe_lt_coe ((J.τ_mono p (p.trans (lt_add_one t)) (lt_add_one t)).trans_le (J.good_hi n (p.trans (lt_add_one t))).time_le)

theorem continuousAt_τ (p : 0 < t) : ContinuousAt J.τ t := by
  have near : ∀ᶠ s in 𝓝 t, IsRad (J.gauss s) ∧ J.τ s ∈ Icc (J.τ (t / 2)) (J.τ (t + 1)) := by
    filter_upwards [Ioo_mem_nhds (half_lt_self p) (lt_add_one t)] with s ⟨a, b⟩
    have q := (half_pos p).trans a
    exact ⟨.gauss J q, (J.τ_mono (half_pos p) q a).le, (J.τ_mono q (q.trans b) b).le⟩
  refine tendsto_order.2 ⟨fun r l => ?_, fun r l => ?_⟩ <;> by_contra n
  · exact l.not_ge (time_cluster (J.weakly_gauss t) (((not_eventually.1 n).and_eventually near).mono fun _ k => ⟨k.2.1, k.2.2.1, not_lt.1 k.1⟩)).2.2
  · exact l.not_ge (time_cluster (J.weakly_gauss t) (((not_eventually.1 n).and_eventually near).mono fun _ k => ⟨k.2.1, not_lt.1 k.1, k.2.2.2⟩)).2.1

theorem exists_τ (a : level J.lo < r) (b : r < level J.hi) : r ∈ J.τ '' Ioi 0 := by
  obtain ⟨s, p, l⟩ : ∃ s > 0, J.τ s ≤ r := by
    by_contra! n
    exact a.not_ge (level_cluster J.weakly_lo (Eventually.frequently (eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun s m =>
      ⟨.gauss J m.1, (n s m.1).le, (J.τ_mono m.1 (m.1.trans m.2) m.2).le⟩))).1
  obtain ⟨t, q, k⟩ : ∃ t > 0, r ≤ J.τ t := by
    by_contra! n
    exact b.not_ge (level_cluster J.weakly_hi ((eventually_gt_atTop 1).frequently.mono fun s m =>
      have p := one_pos.trans m; ⟨.gauss J p, (J.τ_mono (mem_Ioi.2 one_pos) p m).le, (n s p).le⟩)).2
  exact isPreconnected_Ioi.intermediate_value p q (fun _ p => (J.continuousAt_τ p).continuousWithinAt) ⟨l, k⟩

end Jump

theorem isRad_of_level (k : level e = r) : IsRad (dirac e.1) ∧ time (dirac e.1) = r :=
  (level_mem.1 ⟨k.ge, k.le⟩).imp (fun n => .ball n.1 n.2) fun l => l.2.antisymm l.1

variable (X) in
theorem exists_rad (r : ℝ) : ∃ ω : Meas X, IsRad ω ∧ time ω = r :=
  (exists_level X r).elim (fun ⟨_, k⟩ => ⟨_, isRad_of_level k⟩) fun ⟨J, a, b⟩ => let ⟨_, p, e⟩ := J.exists_τ a b; ⟨_, .gauss J p, e⟩

variable (X) in
def rad (r : ℝ) : Meas X := (exists_rad X r).choose

theorem isRad_rad (r) : IsRad (rad X r) := (exists_rad X r).choose_spec.1
@[simp] theorem time_rad (r) : time (rad X r) = r := (exists_rad X r).choose_spec.2
theorem IsRad.rad_time (k : IsRad ω) : rad X (time ω) = ω := (isRad_rad _).eq k (time_rad _)
theorem good_rad (l : s ≤ t) : Good (rad X s - rad X t) := (isRad_rad s).good (isRad_rad t) (by simpa)
theorem rad_level (k : level e = r) : rad X r = dirac e.1 := (isRad_of_level k).2 ▸ (isRad_of_level k).1.rad_time
theorem Jump.rad_τ (J : Jump X) (p : 0 < t) : rad X (J.τ t) = J.gauss t := (IsRad.gauss J p).rad_time

variable (X) in
theorem rad_cases (r : ℝ) : (∃ e : Idem X, level e = r) ∨ ∃ J : Jump X, ∃ t > 0, J.τ t = r := (exists_level X r).imp_right fun ⟨J, a, b⟩ => ⟨J, J.exists_τ a b⟩

theorem under_rad (l : r ≤ level f) : Under (rad X r) f := by
  obtain ⟨e, k⟩ | ⟨J, t, p, rfl⟩ := rad_cases X r
  · exact rad_level k ▸ (under_dirac e).mono (level_mono.le_iff_le.1 (k.trans_le l))
  · exact J.rad_τ p ▸ (J.under_gauss t).mono (J.cov.ge_of_gt (level_mono.lt_iff_lt.1 ((J.lo_lt p).trans_le l)))

theorem mul_rad (l : level e ≤ r) : dirac e.1 ⊚ rad X r = rad X r := by
  obtain ⟨f, k⟩ | ⟨J, t, p, rfl⟩ := rad_cases X r
  · rw [rad_level k, dirac_mul_dirac, Idem.le_def.1 (level_mono.le_iff_le.1 (l.trans k.ge))]
  · rw [J.rad_τ p, ← J.lo_mul, ← mul_mul, dirac_mul_dirac, Idem.le_def.1 (J.cov.le_of_lt (level_mono.lt_iff_lt.1 (l.trans_lt (J.lt_hi p))))]

theorem rad_mul (l : s ≤ t) : rad X s ⊚ rad X t = rad X t ∨ ∃ J : Jump X, ∃ a > 0, ∃ b > 0, J.τ a = s ∧ J.τ b = t := by
  have key {e : Idem X} (a : s ≤ level e) (b : level e ≤ t) : rad X s ⊚ rad X t = rad X t := by rw [← mul_rad b, ← mul_mul, (under_rad a).mul (isRad_rad s).one]
  obtain ⟨e, k⟩ | ⟨J, a, p, rfl⟩ := rad_cases X s
  · exact .inl (key k.ge (k.trans_le (EReal.coe_le_coe l)))
  · exact (le_or_gt ..).imp (key (J.lt_hi p).le) fun k => let ⟨b, q, e⟩ := J.exists_τ ((J.lo_lt p).trans_le (EReal.coe_le_coe l)) k; ⟨J, a, p, b, q, rfl, e⟩

end Grand.Ball
