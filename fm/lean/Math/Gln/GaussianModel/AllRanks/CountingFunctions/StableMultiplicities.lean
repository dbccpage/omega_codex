import Gln.GaussianModel.AllRanks.CountingFunctions.LayerComparison

noncomputable section
namespace Grand.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type} {φ : Scaling k} {H : Sizes k} {𝒰 : Ultrafilter I} {d : ℕ}

theorem exists_diagonal_base [Unbounded (𝒰 : Filter I)] {L : Filter ((I → Sys Ω) × (I → ℝ))} [L.NeBot] {h : (I → Sys Ω) → ℝ → ℝ} {s : Set (I → Sys Ω)}
    (small : ∀ δ > 0, ∀ᶠ p in L, H.Within 𝒰 p.1 1 δ ∧ ∀ n, 0 < p.2 n) (c : s.Countable)
    (lim : ∀ N, Systems k 𝒰 N → ∀ Λ ≥ 0, Tendsto (fun p => hullIn k 𝒰 (p.1 * N) p.2 Λ) L (𝓝 (h N Λ))) :
    ∃ P κ, H.Negligible 𝒰 P ∧ (∀ n, 0 < κ n) ∧ ∀ N ∈ s, Systems k 𝒰 N → ∀ Λ ≥ 0, hullIn k 𝒰 (P * N) κ Λ = h N Λ := by
  have := c.to_subtype
  let q (m : ℕ × Option (s × ℚ)) (n : I) (P : Sys Ω) (κ : ℝ) : Prop := m.2.elim (P.Over k ⊤ ∧ H.tilt P 1 ≤ 1 / (m.1 + 1)) fun x =>
    Systems k 𝒰 x.1.1 → dist ((P * x.1.1 n).hull k (|(x.2 : ℝ)| * κ) / κ) (h x.1 |(x.2 : ℝ)|) < 1 / (m.1 + 1)
  have ev (m) : ∀ᶠ p in L, ∀ᶠ n in 𝒰, q m n (p.1 n) (p.2 n) := by
    obtain ⟨m, _ | ⟨N, y⟩⟩ := m
    · exact (small _ (by positivity)).mono fun _ h => h.1
    · simp only [q, Option.elim, eventually_imp_distrib_left]; intro x
      filter_upwards [small 1 one_pos, Metric.tendsto_nhds.1 (lim N x _ (abs_nonneg (y : ℝ))) (1 / (m + 1)) (by positivity)] with p w lt
      exact ((tendsto_hullIn (w.1.systems.mul x) w.2 (abs_nonneg _)).dist tendsto_const_nhds).eventually_lt_const lt
  obtain ⟨a, all⟩ := exists_diagonal (l := (𝒰 : Filter I)) (A := fun _ => Sys Ω × Set.Ioi (0 : ℝ)) (p := fun m n a => q m n a.1 a.2) fun t => by
    obtain ⟨p, w, e⟩ := ((small 1 one_pos).and ((eventually_all_finset t).2 fun m _ => ev m)).exists
    exact ((eventually_all_finset t).2 e).mono fun n h => ⟨⟨p.1 n, p.2 n, w.2 n⟩, h⟩
  have neg : H.Negligible 𝒰 fun n => (a n).1 := fun δ p =>
    have ⟨m, lt⟩ := exists_nat_one_div_lt p
    (all (m, none)).mono fun _ h => ⟨h.1, h.2.trans lt.le⟩
  have pos (n) : 0 < (a n).2.1 := (a n).2.2
  refine ⟨_, _, neg, pos, fun N mem x Λ l => ?_⟩
  have lip {X : I → Sys Ω} {κ} (x : Systems k 𝒰 X) (p : ∀ n, 0 < κ n) : LipschitzWith 1 fun Λ : ℝ => hullIn k 𝒰 X κ |Λ| := .of_le_add fun u v => by
    obtain l | l := le_total |u| |v|
    · exact (hullIn_mono x p (abs_nonneg _) l).trans (by simp)
    · exact (hullIn_le_add x p (abs_nonneg _) l).trans (by gcongr; exact abs_sub_abs_le_abs_sub u v)
  have lip' : LipschitzWith 1 fun Λ : ℝ => h N |Λ| := (isClosed_setOfPred_lipschitzWith 1).mem_of_tendsto
    (tendsto_pi_nhds.2 fun Λ : ℝ => lim N x _ (abs_nonneg Λ)) ((small 1 one_pos).mono fun p w => lip (w.1.systems.mul x) w.2)
  rw [← abs_of_nonneg l]
  refine congr_fun (Rat.denseRange_cast.equalizer (lip (neg.systems.mul x) pos).continuous lip'.continuous (funext fun y => ?_)) Λ
  exact Tendsto.limUnder_eq (Metric.nhds_basis_ball_inv_nat_succ.tendsto_right_iff.2 fun m _ => (all (m, some (⟨N, mem⟩, y))).mono fun _ h => h x)

namespace Pad
variable (φ H 𝒰 d) (B : I → Sys Ω)

def hull (N : I → Sys Ω) (Λ : ℝ) : ℝ := sInf {x | ∃ ε δ 𝒵 T κ a, Pad φ H 𝒰 d B ε δ 𝒵 T κ ∧ hullIn k 𝒰 (T a * N) κ Λ + 9 * ε * Λ = x}

def late : Filter ((I → Sys Ω) × (I → ℝ)) where
  sets := {U | ∃ s : Set (I → Sys Ω), s.Countable ∧ ∀ᶠ ε in 𝓝[>] 0, ∀ δ 𝒵 T κ, s ⊆ 𝒵 → Pad φ H 𝒰 d B ε δ 𝒵 T κ → ∀ᶠ c in atBot, (T c, κ) ∈ U}
  univ_sets := ⟨∅, by simp⟩
  sets_of_superset h le := h.imp fun _ h => ⟨h.1, h.2.mono fun _ h _ _ _ _ s p => (h _ _ _ _ s p).mono fun _ m => le m⟩
  inter_sets := fun ⟨_, c, h⟩ ⟨_, c', h'⟩ => ⟨_, c.union c', (h.and h').mono fun _ h _ _ _ _ s p =>
    (h.1 _ _ _ _ (Set.union_subset_iff.1 s).1 p).and (h.2 _ _ _ _ (Set.union_subset_iff.1 s).2 p)⟩

variable {φ H 𝒰 d B} {N : I → Sys Ω} {Λ θ : ℝ}

theorem hull_le {ε δ 𝒵 T κ} (t : Pad φ H 𝒰 d B ε δ 𝒵 T κ) (x : Systems k 𝒰 N) (l : 0 ≤ Λ) (a) : hull φ H 𝒰 d B N Λ ≤ hullIn k 𝒰 (T a * N) κ Λ + 9 * ε * Λ := by
  refine csInf_le ⟨0, ?_⟩ ⟨_, _, _, _, _, a, t, rfl⟩
  rintro _ ⟨ε, δ, 𝒵, T, κ, a, t, rfl⟩
  have := t.ε0
  exact add_nonneg (hullIn_nonneg ((t.systems a).mul x) t.pos l) (by positivity)

theorem eventually_within_and_pos (δ) (p : 0 < δ) : ∀ᶠ p in late φ H 𝒰 d B, H.Within 𝒰 p.1 1 δ ∧ ∀ n, 0 < p.2 n := ⟨∅, by simp, .of_forall fun _ _ _ _ _ _ t =>
  have ⟨s, h⟩ := t.small
  (eventually_mul_zpow_le s p).mono fun c l => ⟨(h c 1 one_pos).mono l, t.pos⟩⟩

variable [Complete Ω] [Unbounded (𝒰 : Filter I)] (r : Rough φ H 𝒰 d B)
include r

theorem limitFilter_neBot : (late φ H 𝒰 d B).NeBot := forall_mem_nonempty_iff_neBot.1 fun U ⟨s, c, h⟩ => by
  obtain ⟨ε, h, m⟩ := (h.and (Ioc_mem_nhdsGT one_half_pos)).exists
  obtain ⟨δ, -, e⟩ := r.exists_pad m.1 m.2
  obtain ⟨𝒵, T, κ, le, t⟩ := e s c
  exact ⟨_, (h _ _ _ _ le t).exists.choose_spec⟩

theorem exists_lt (N : I → Sys Ω) (Λ : ℝ) (p : 0 < θ) :
    ∃ ε δ 𝒵 T κ a, Pad φ H 𝒰 d B ε δ 𝒵 T κ ∧ hullIn k 𝒰 (T a * N) κ Λ + 9 * ε * Λ < hull φ H 𝒰 d B N Λ + θ := by
  obtain ⟨δ, -, e⟩ := r.exists_pad one_half_pos le_rfl
  obtain ⟨𝒵, T, κ, -, t⟩ := e ∅ (by simp)
  obtain ⟨_, ⟨ε, δ, 𝒵, T, κ, a, t, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (by exact ⟨_, _, _, _, _, _, 0, t, rfl⟩) (lt_add_of_pos_right (hull φ H 𝒰 d B N Λ) p)
  exact ⟨_, _, _, _, _, a, t, lt⟩

theorem exists_eventually_hullIn_add_lt_hull (x : Systems k 𝒰 N) (l : 0 ≤ Λ) (p : 0 < θ) : ∃ (T : ℤ → I → Sys Ω) (a : ℤ), ∀ᶠ ε in 𝓝[>] 0, ∀ δ 𝒵 S κ Z, Pad φ H 𝒰 d B ε δ 𝒵 S κ →
    H.Within 𝒰 Z (2 ^ a) (δ / 3 * 2 ^ a) → Set.range (T · * Z) ⊆ 𝒵 →
      ∀ᶠ c in atBot, hullIn k 𝒰 (S c * (Z * N)) κ Λ + 9 * ε * Λ < hull φ H 𝒰 d B N Λ + θ := by
  obtain ⟨ε', δ', 𝒵', T, κ', a, t, lt⟩ := exists_lt r N Λ p
  have : ∀ᶠ ε in 𝓝 (0 : ℝ), hullIn k 𝒰 (T a * N) κ' Λ + 9 * ε' * Λ + 9 * ε * Λ < hull φ H 𝒰 d B N Λ + θ :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using lt)
  use T, a
  filter_upwards [nhdsWithin_le_nhds this, Ioc_mem_nhdsGT t.ε0] with ε (lt : _ < _) m δ 𝒵 S κ Z s z le
  exact (compare r (s.mono m.2 t.ε1) t z (fun c => le ⟨c, rfl⟩) x l).mono fun c h => by linarith

theorem tendsto_hull (N) (x : Systems k 𝒰 N) (Λ) (l : 0 ≤ Λ) :
    Tendsto (fun p => hullIn k 𝒰 (p.1 * N) p.2 Λ) (late φ H 𝒰 d B) (𝓝 (hull φ H 𝒰 d B N Λ)) := by
  refine tendsto_order.2 ⟨fun y lt => ⟨∅, by simp, ?_⟩, fun y lt => ?_⟩
  · have : ∀ᶠ ε in 𝓝 (0 : ℝ), y + 9 * ε * Λ < hull φ H 𝒰 d B N Λ := ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using lt)
    filter_upwards [nhdsWithin_le_nhds this] with ε (lt : _ < _) δ 𝒵 T κ _ t
    exact .of_forall fun c => lt_of_add_lt_add_right (lt.trans_le (t.hull_le x l c))
  · obtain ⟨T, a, h⟩ := exists_eventually_hullIn_add_lt_hull r x l (sub_pos.2 lt)
    refine ⟨_, Set.countable_range (T · * 1), h.mono fun ε h δ 𝒵 S κ le s => ?_⟩
    have := s.δ0
    have := s.ε0
    refine (h _ _ _ _ 1 s (Sizes.Negligible.one.within (by positivity) (by positivity)) le).mono fun c h => ?_
    rw [one_mul, add_sub_cancel] at h
    exact (le_add_of_nonneg_right (by positivity)).trans_lt h

theorem hull_small (x : Systems k 𝒰 N) (l : 0 ≤ Λ) (p : 0 < θ) : ∃ δ > 0, ∀ Z, H.Within 𝒰 Z 1 δ → hull φ H 𝒰 d B (Z * N) Λ ≤ hull φ H 𝒰 d B N Λ + θ := by
  obtain ⟨T, a, h⟩ := exists_eventually_hullIn_add_lt_hull r x l p
  obtain ⟨ε, h, m⟩ := (h.and (Ioc_mem_nhdsGT one_half_pos)).exists
  obtain ⟨δ, δ0, e⟩ := r.exists_pad m.1 m.2
  refine ⟨δ / 3 * 2 ^ a / max (2 ^ a) 1, by positivity, fun Z z => ?_⟩
  obtain ⟨𝒵, S, κ, le, s⟩ := e _ (Set.countable_range (T · * Z))
  obtain ⟨c, lt⟩ := (h _ _ _ _ Z s (((z.scale zero_le_one (le_max_right (2 ^ a) 1)).anti (by positivity) (by simp)).mono
    (mul_div_cancel₀ _ (by positivity)).le) le).exists
  exact (s.hull_le (z.systems.mul x) l c).trans lt.le

theorem hull_flow_le (x : Systems k 𝒰 N) (l : 0 ≤ Λ) (e : ℤ) :
    hull φ H 𝒰 d B (fun n => φ.flow (2 ^ e) (N n)) ((2 ^ e) ^ d * Λ) ≤ (2 ^ e) ^ d * hull φ H 𝒰 d B N Λ := by
  have q : (0 : ℝ) < (2 ^ e) ^ d := by positivity
  refine (div_le_iff₀' q).1 (le_of_forall_pos_le_add fun θ p => ?_)
  obtain ⟨ε, δ, 𝒵, T, κ, a, t, lt⟩ := exists_lt r N Λ p
  have h := (t.flow r.scales e).hull_le (x.flow φ (2 ^ e)) (mul_nonneg q.le l) (a + e)
  have eq (κ Λ) : hullIn k 𝒰 ((fun n => φ.flow (2 ^ e) (T a n)) * fun n => φ.flow (2 ^ e) (N n)) κ Λ = hullIn k 𝒰 (T a * N) κ Λ := by
    simp only [hullIn, Pi.mul_apply, ← map_mul, φ.hull_flow]
  simp only [add_sub_cancel_right] at h
  rw [eq, hullIn_unit ((t.systems a).mul x) t.pos (inv_pos.2 q) (mul_nonneg q.le l), inv_mul_cancel_left₀ q.ne', div_inv_eq_mul] at h
  exact le_trans ((div_le_iff₀ q).2 (by linarith)) lt.le

theorem hull_box : ∀ᶠ l in slow (𝒰 : Filter I), H.Bounded 𝒰 (fun n => φ.box (B n) (-l n) 0) ∧
    ∀ Λ ≥ 0, hull φ H 𝒰 d B (fun n => φ.box (B n) (-l n) 0) Λ = min 1 Λ := by
  obtain ⟨s, -, h⟩ := r.bounded.exists_slow_box r.scales
  filter_upwards [h, slow_tendsto] with m h lim
  have w (a) := (h a 1 one_pos).systems
  have := limitFilter_neBot r
  refine ⟨⟨_, h 0⟩, fun Λ l => tendsto_nhds_unique (tendsto_hull r _ (w 0) Λ l) (Metric.tendsto_nhds.2 fun θ p => ?_)⟩
  have : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ^ 4 / 2 < θ ∧ Λ * ε ^ 4 < 2 :=
    (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)).and (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp))
  refine ⟨_, Set.countable_range fun c n => φ.box (B n) (-m n) c, Eventually.mono (nhdsWithin_le_nhds this) fun ε e δ 𝒵 T κ le t => ?_⟩
  filter_upwards [eventually_le_atBot 0, eventually_mul_zpow_le s t.δ0] with c c0 low
  have := t.ε0
  have key : ∀ᶠ n in 𝒰, (T c n * φ.box (B n) (-m n) 0).hull k (Λ * κ n) ∈ Set.Icc ((min 1 Λ - ε ^ 4 / 2) * κ n) ((1 + ε ^ 4 / 2) * κ n) := by
    filter_upwards [t.lo 0, t.hi 0 (le ⟨c, rfl⟩) ((h c _ (by simp)).mono (by simpa)), t.step c0, t.systems 0, w c, lim.eventually_ge_atTop c.natAbs] with n lo hi step o w big
    simp only [zpow_zero, one_pow, one_mul] at lo hi
    have := t.pos n
    rw [← φ.box_mul_box _ (by omega : -(m n : ℤ) ≤ c) c0, ← mul_assoc, mul_right_comm, step]
    constructor
    · have a := lo.trans (Sys.hull_le_mul r.rich o.source w this.le)
      have z : 0 ≤ min 1 Λ := by positivity
      refine le_trans ?_ ((Sys.mul_hull_le this.le z (min_le_left ..)).trans (Sys.hull_mono (by positivity) (by gcongr; simp)))
      linear_combination min 1 Λ * a + ε ^ 4 / 2 * κ n * min_le_left 1 Λ
    · exact (Sys.hull_mono (by positivity) (by gcongr ?_ * _; exact (le_div_iff₀ (by positivity)).2 e.2.le)).trans hi
  have o := (t.systems c).mul (w 0)
  have a := le_hullIn_of_eventually o t.pos l (key.mono fun _ h => h.1)
  have b := hullIn_le_of_eventually o t.pos l (key.mono fun _ h => h.2)
  have b' := hullIn_le o t.pos l
  change |hullIn k 𝒰 _ κ Λ - _| < θ
  rw [abs_lt]; constructor <;> obtain q | q := min_choice 1 Λ <;> linarith [e.1]

end Pad

theorem Rough.exists_stable [Complete Ω] [Unbounded (𝒰 : Filter I)] {B} (r : Rough φ H 𝒰 d B) : ∃ 𝓢 : Stable φ H 𝒰 d, ∀ᶠ l in slow (𝒰 : Filter I),
    H.Bounded 𝒰 (fun n => φ.box (B n) (-l n) 0) ∧ ∀ Λ ≥ 0, 𝓢.hull (fun n => φ.box (B n) (-l n) 0) Λ = min 1 Λ := by
  have := Pad.limitFilter_neBot r
  obtain ⟨_, w, e⟩ := (Pad.hull_box r).exists
  refine ⟨⟨r.rich, r.scales, Pad.hull φ H 𝒰 d B, fun c => exists_diagonal_base Pad.eventually_within_and_pos c (Pad.tendsto_hull r), Pad.hull_small r,
    fun {N Λ} x l => le_antisymm (by simpa using Pad.hull_flow_le r x l 1) ?_, _, 1, w, one_pos, e⟩, Pad.hull_box r⟩
  simpa [φ.flow_flow, le_inv_mul_iff₀] using Pad.hull_flow_le (Λ := 2 ^ d * Λ) r (x.flow φ 2) (by positivity) (-1)

end Grand.Count
