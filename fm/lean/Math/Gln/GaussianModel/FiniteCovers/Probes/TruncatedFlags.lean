import Gln.GaussianModel.FiniteCovers.Probes.ChainRanks

noncomputable section
namespace FiniteCoverTheory.Probes.FlagTruncation
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set Filter

variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] {Y Y' : ℝ → α} {a b : ℝ}

def trunc (b : ℝ) (y : GaussianFoundations.Flag α) : GaussianFoundations.Flag α := y.comp _ ((Score.max (-b)).comp (.min b))

theorem trunc_apply (y : GaussianFoundations.Flag α) (t) : trunc b y t = if t ≤ -b then ⊤ else if t ≤ b then y t else ⊥ := by
  split_ifs
  exacts [comp_apply_top _ _ (by grind), Flag.comp_apply _ _ (by grind), comp_apply_bot _ _ (by grind)]

theorem trunc_lawSupportedIn_Icc (p : 0 ≤ b) (y : GaussianFoundations.Flag α) : (trunc b y).LawSupportedIn (Icc (-b) b) := lawSupportedIn_comp _ _ measurableSet_Icc (by grind)

theorem dist_trunc_le (p : 0 < b) (y : GaussianFoundations.Flag α) : dist y (trunc b y) ≤ ‖y‖ ^ 2 / b := by
  rw [dist_comm, trunc, dist_comp, Flag.norm_sq, ← integral_div]
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (y.integrable_sq.div_const b) (.of_forall fun x => (le_div_iff₀ p).2 ?_)
  obtain l | l := le_total |x| b
  · simp [(abs_le.1 l).1, (abs_le.1 l).2, sq_nonneg]
  · rw [← sq_abs, sq]; exact mul_le_mul (by grind) l p.le (abs_nonneg x)

theorem pair_sub_le {y z : GaussianFoundations.Flag α} {y' z' : GaussianFoundations.Flag β} {g : ℝ → ℝ} {G : ℝ} (p : 0 ≤ b) (m : y'.mean ≤ y.mean) (r : ∀ t, rk (z' t) = rk (z t))
    (i : Integrates g G) (l : ∀ s t, rk (y s ⊓ z t) - rk (y' s ⊓ z' t) ≤ g s) : pair y (trunc b z) - pair y' (trunc b z') ≤ (b - -b) * G := by
  refine ((integrates_pair ..).sub (integrates_pair ..)).le (integrates_Ioc (by linarith) G) fun t => ?_
  obtain c | c := le_or_gt t (-b)
  · simp [trunc_apply, c, c.not_gt, c.trans (neg_nonpos.2 p)]
  obtain d | d := lt_or_ge b t
  · simp [trunc_apply, c.not_ge, d.not_ge, (p.trans_lt d).not_ge]
  have := ((integrates_meanOn y (z t)).sub (integrates_meanOn y' (z' t))).le i fun s => by rw [r, sub_sub_sub_cancel_right]; exact l s t
  simp only [trunc_apply, c.not_ge, d, ↓reduceIte, indicator_of_mem (show t ∈ Ioc _ _ from ⟨c, d⟩)]
  split_ifs <;> linarith

theorem tame (h : Antitone Y) (a b : ℝ) : Tame fun t => if t ≤ a then ⊤ else if t ≤ b then Y t else ⊥ := by
  refine .of_bounded (a := a) (b := max a b + 1) (fun s t l => ?_) (by simp) (by grind)
  split_ifs <;> first | (exfalso; linarith) | exact h l | simp

variable [CompleteSpace α]

def clip (h : Antitone Y) (a b : ℝ) : GaussianFoundations.Flag α := reg _ (tame h a b)

theorem ae_clip_eq_ite (h : Antitone Y) (a b : ℝ) : ∀ᵐ t, clip h a b t = if t ≤ a then ⊤ else if t ≤ b then Y t else ⊥ := reg_ae _

theorem lawSupportedIn_clip (h : Antitone Y) (l : a ≤ b) : (clip h a b).LawSupportedIn (Icc a b) :=
  lawSupportedIn_Icc_iff.2 ⟨top_unique ((le_reg _ a).trans' (by simp)), fun t p => let ⟨s, x, y⟩ := exists_between p
    bot_unique ((reg_le _ y).trans (by simp [x.not_ge, (l.trans_lt x).not_ge]))⟩

theorem in_truncation (h : Antitone Y) {P : α → Prop} (c : IsClosed {X | P X}) (bot : P ⊥) (top : P ⊤) (k : ∀ t, P (Y t)) : (clip h a b).In P :=
  (near_reg _).isIn c fun t => by split_ifs; exacts [top, k t, bot]

theorem dist_truncation_le₂ (h : Antitone Y) (h' : Antitone Y') {g : ℝ → ℝ} {G : ℝ} (i : Integrates g G) (p : ∀ t, 0 ≤ g t)
    (l : ∀ t ∈ Ioc a b, dist (Y t) (Y' t) ≤ g t) : dist (clip h a b) (clip h' a b) ≤ G := by
  rw [← (integrates_dist ..).2, ← i.2]
  refine integral_mono_ae (integrates_dist ..).1 i.1 ?_
  filter_upwards [ae_clip_eq_ite h a b, ae_clip_eq_ite h' a b] with t x y
  rw [x, y]; split_ifs with c d
  exacts [by simp [p], l t ⟨not_le.1 c, d⟩, by simp [p]]

omit [CompleteSpace α] in
theorem antitone_val {K : α} (F : GaussianFoundations.Flag (Jets K)) : Antitone fun t => (F t).1 := fun _ _ l => F.antitone l

theorem map_clip {K : α} (F : GaussianFoundations.Flag (Jets K)) (b) : (clip (antitone_val F) (-b) b).map (jet K) = trunc b F :=
  ext_ae ((ae_clip_eq_ite (antitone_val F) (-b) b).mono fun t e => by rw [Flag.map_apply, e, trunc_apply]; split_ifs <;> simp)

end FiniteCoverTheory.Probes.FlagTruncation
