import Gln.GaussianModel.Foundations.Flag.Main

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  {y z : Flag α} {y' z' : Flag β} {b η : ℝ}

structure HasFiniteBoundedLaw (b : ℝ) (y : Flag α) : Prop where
  nonneg : 0 ≤ b
  finite : ∃ S : Set ℝ, S.Finite ∧ y.LawSupportedIn S
  lawSupportedInIcc : y.LawSupportedIn (Icc (-b) b)

open Classical in
def through (y : Flag α) (f : α → β) : Flag β := if h : ∃ z : Flag β, ∀ t, z t = f (y t) then h.choose else 0

theorem LawSupportedIn.of_steps {S : Set ℝ} (h : y.LawSupportedIn S) (c : IsClosed S) (e : ∀ s t, y s = y t → y' s = y' t) : y'.LawSupportedIn S := by
  refine measure_null_of_locally_null _ fun x m => ?_
  obtain ⟨a, b, ⟨l, r⟩, k⟩ := mem_nhds_iff_exists_Ioo_subset.1 (c.isOpen_compl.mem_nhds m)
  obtain ⟨a', l, l'⟩ := exists_between l
  refine ⟨Ico a' b, nhdsWithin_le_nhds (Ico_mem_nhds l' r), (measureReal_eq_zero_iff).1 ?_⟩
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 (l'.trans r).le) measurableSet_Ici, law_Ici, law_Ici,
    e a' b (h.step_eq fun u s => ⟨fun p => not_lt.1 fun q => k ⟨l.trans_le p, q⟩ s, (l'.trans r).le.trans⟩), sub_self]

namespace HasFiniteBoundedLaw
variable (h : y.HasFiniteBoundedLaw b)
include h

theorem isFinite : y.IsFinite := let ⟨_, f, s⟩ := h.finite; s.isFinite f

theorem eq_top {t} (l : t ≤ -b) : y t = ⊤ := top_unique ((lawSupportedIn_Icc_iff.1 h.lawSupportedInIcc).1.ge.trans (y.antitone l))

theorem eq_bot {t} (l : b < t) : y t = ⊥ := (lawSupportedIn_Icc_iff.1 h.lawSupportedInIcc).2 t l

theorem mono {b'} (l : b ≤ b') : y.HasFiniteBoundedLaw b' := ⟨h.nonneg.trans l, h.finite, h.lawSupportedInIcc.mono (Icc_subset_Icc (neg_le_neg l) l)⟩

theorem of_steps (f : α → β) (e : ∀ t, y' t = f (y t)) : y'.HasFiniteBoundedLaw b :=
  have k (s t) (q : y s = y t) : y' s = y' t := by rw [e, e, q]
  ⟨h.nonneg, h.finite.imp fun _ s => ⟨s.1, s.2.of_steps s.1.isClosed k⟩, h.lawSupportedInIcc.of_steps isClosed_Icc k⟩

theorem map (f : Map α β) : (y.map f).HasFiniteBoundedLaw b := h.of_steps f fun _ => rfl

theorem through_apply {f : α → β} (m : Antitone fun t => f (y t)) (bot : f ⊥ = ⊥) (top : f ⊤ = ⊤) (t) : y.through f t = f (y t) := by
  obtain ⟨S, fin, s⟩ := h.finite
  suffices k : ∃ z : Flag β, ∀ t, z t = f (y t) by rw [through, dite_eq_left k, k.choose_spec]
  refine ⟨ofSteps _ (.of_bounded m (a := -b) (b := b + 1) (by rwa [h.eq_top le_rfl]) (by rwa [h.eq_bot (lt_add_one b)])) fun t =>
    tendsto_const_nhds.congr' ?_, fun _ => rfl⟩
  have : ∀ᶠ u in 𝓝 t, ∀ x ∈ S, x < t → x < u := fin.eventually_all.2 fun x _ => eventually_imp_distrib_left.2 lt_mem_nhds
  filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with u k (l : u < t)
  rw [s.step_eq (s := t) (t := u) fun x m => ⟨l.le.trans, le_imp_le_of_lt_imp_lt (k x m)⟩]

end HasFiniteBoundedLaw

theorem indicator_few_one (X : α) : (ind X).HasFiniteBoundedLaw 1 := by
  have : (ind X).LawSupportedIn {0, 1} := by
    have a : (ind X).LawSupportedIn (Icc 0 1) := lawSupportedIn_Icc_iff.2 ⟨by simp [ind_apply], fun t l => by simp [ind_apply, l.not_ge, (zero_lt_one.trans l).not_ge]⟩
    have b : (ind X).law (Ioo 0 1) = 0 := measure_null_of_locally_null _ fun x ⟨l, r⟩ => by
      obtain ⟨s, p, l⟩ := exists_between l
      refine ⟨Ico s 1, nhdsWithin_le_nhds (Ico_mem_nhds l r), (measureReal_eq_zero_iff).1 ?_⟩
      rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 (l.trans r).le) measurableSet_Ici]
      simp [ind_apply, p.not_ge, (l.trans r).le, zero_lt_one.not_ge]
    filter_upwards [a, measure_eq_zero_iff_ae_notMem.1 b] with x; grind
  exact ⟨zero_le_one, ⟨_, toFinite _, this⟩, this.mono (by simp [insert_subset_iff])⟩

theorem Integrates.le_of_bounded {f : ℝ → ℝ} {v : ℝ} (h : Integrates f v) (p : 0 ≤ b) (l : ∀ t, f t ≤ η) (o : ∀ t, t < -b ∨ b < t → f t ≤ 0) :
    v ≤ 2 * b * η := by
  refine h.le (g := (Icc (-b) b).indicator fun _ => η) ⟨(integrableOn_const (by simp)).integrable_indicator measurableSet_Icc, ?_⟩ fun t => ?_
  · rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
  · by_cases m : t ∈ Icc (-b) b
    · rw [indicator_of_mem m]; exact l t
    · rw [indicator_of_notMem m]; exact o t (by grind)

theorem HasFiniteBoundedLaw.dist_le (h : y.HasFiniteBoundedLaw b) (k : z.HasFiniteBoundedLaw b) (l : ∀ t, dist (y t) (z t) ≤ η) : dist y z ≤ 2 * b * η :=
  (integrates_dist y z).le_of_bounded h.nonneg l fun t o => by
    rcases o with o | o
    · simp [h.eq_top o.le, k.eq_top o.le]
    · simp [h.eq_bot o, k.eq_bot o]

theorem HasFiniteBoundedLaw.integrates (h : y.HasFiniteBoundedLaw b) (X : α) : Integrates (fun s => if -b < s then rk (y s ⊓ X) else 0) (y.meanOn X + b * rk X) :=
  ((integrates_meanOn y X).sub (integrates_meanOn (const (-b)) X)).congr (fun s => by
    by_cases l : s ≤ -b
    · simp [const_apply, l, l.not_gt, h.eq_top l]
    · simp [const_apply, l, not_le.1 l]) (by simp)

theorem HasFiniteBoundedLaw.integrates_pair (h : z.HasFiniteBoundedLaw b) (y : Flag α) :
    Integrates (fun t => if -b < t then y.meanOn (z t) + b * rk (z t) else 0) (pair y z + b * (y.mean + z.mean + b * rk (⊤ : α))) :=
  (((Flag.integrates_pair y z).sub (Flag.integrates_pair y (const (-b)))).add ((h.integrates ⊤).mul b)).congr (fun s => by
    by_cases l : s ≤ -b
    · simp [const_apply, l, l.not_gt, h.eq_top l]
    · simp [const_apply, l, not_le.1 l]) (by simp; ring)

theorem HasFiniteBoundedLaw.pair_le (h : y.HasFiniteBoundedLaw b) (k : z.HasFiniteBoundedLaw b) (h' : y'.HasFiniteBoundedLaw b) (k' : z'.HasFiniteBoundedLaw b) (top : rk (⊤ : α) = rk (⊤ : β)) (e : y.mean = y'.mean)
    (e' : z.mean = z'.mean) (l : ∀ s t, rk (y s ⊓ z t) ≤ rk (y' s ⊓ z' t) + η) : pair y z ≤ pair y' z' + 4 * b ^ 2 * η := by
  have p := h.nonneg
  have n : 0 ≤ η := by simpa [h.eq_bot (lt_add_one b), h'.eq_bot (lt_add_one b)] using l (b + 1) 0
  have one (t) := ((h.integrates (z t)).sub (h'.integrates (z' t))).le_of_bounded (η := η) p
    (fun s => by split <;> linarith [l s t]) fun s o => by
      rcases o with o | o
      · simp [o.not_gt]
      · simp [h.eq_bot o, h'.eq_bot o]
  have := ((k.integrates_pair y).sub (k'.integrates_pair y')).le_of_bounded (η := 2 * b * η) p
    (fun t => by split; exacts [one t, by rw [sub_self]; positivity]) fun s o => by
      rcases o with o | o
      · simp [o.not_gt]
      · simp [k.eq_bot o, k'.eq_bot o]
  rw [top, e, e'] at this; linarith

end GaussianFoundations.Flag
