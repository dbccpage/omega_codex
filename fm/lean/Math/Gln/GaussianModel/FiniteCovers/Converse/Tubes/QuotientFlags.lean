import Gln.GaussianModel.FiniteCovers.Probes.Flags

noncomputable section
namespace FiniteCoverTheory.Converse.Tubes
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set

variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  {y z : GaussianFoundations.Flag α} {y' z' : GaussianFoundations.Flag β} {b c η κ : ℝ}

def rise (y z : GaussianFoundations.Flag α) : ℝ := ∫ p, max (p.1 - p.2) 0 ^ 2 ∂joint y z

theorem rise_nonneg (y z : GaussianFoundations.Flag α) : 0 ≤ rise y z := integral_nonneg fun _ => sq_nonneg _

theorem rise_add_rise (y z : GaussianFoundations.Flag α) : rise y z + rise z y = d2 y z ^ 2 := by
  rw [rise, rise, integral_swap y z, d2_sq_eq_integral, ← integral_add (memLp_sub y z).pos_part.integrable_sq]
  · congr 1; ext p; rcases le_total p.1 p.2 with h | h <;> simp [h]; ring
  · exact ((memLp_snd y z).sub (memLp_fst y z)).pos_part.integrable_sq

theorem rise_zero_le (y : GaussianFoundations.Flag α) : rise 0 y ≤ ‖y‖ ^ 2 := by
  have := rise_add_rise y 0; rw [d2_zero] at this; linarith [rise_nonneg y 0]

theorem rise_zero (y : GaussianFoundations.Flag α) : rise y 0 = ∫ x, max x 0 ^ 2 ∂y.law := by
  rw [rise, ← const_zero, integral_joint_const y 0 _]; simp

theorem sum_rise_le {ι : Type*} {γ : ι → Type*} [∀ i, Lattice (γ i)] [∀ i, BoundedOrder (γ i)] [∀ i, RankLattice (γ i)] {s : Finset ι}
    {w : ι → ℝ} {y' z' : ∀ i, GaussianFoundations.Flag (γ i)} (h : ∀ a b, ∑ i ∈ s, w i * exc (y' i a) (z' i b) ≤ exc (y a) (z b)) :
    ∑ i ∈ s, w i * rise (y' i) (z' i) ≤ rise y z := by
  have A := integral_posPart_sq (by fun_prop) (memLp_sub y z)
  have B (i) := integral_posPart_sq (by fun_prop) (memLp_sub (y' i) (z' i))
  have := integral_mono (integrable_finsetSum s fun i _ => (B i).1.const_mul (w i)) A.1 fun a =>
    (Integrates.sum s fun i => (integrates_excess_shift (y' i) (z' i) a).mul (w i)).le (integrates_excess_shift y z a) fun _ => h ..
  rw [integral_finsetSum _ fun i _ => (B i).1.const_mul (w i), A.2] at this
  simp only [integral_const_mul, (B _).2, ← mul_div_assoc, ← Finset.sum_div] at this
  unfold rise; linarith

theorem mul_l2Dist_sq_le_of_excess_le (h : ∀ a b, c * exc (y' a) (z' b) ≤ exc (y a) (z b)) (k : ∀ a b, c * exc (z' a) (y' b) ≤ exc (z a) (y b)) :
    c * d2 y' z' ^ 2 ≤ d2 y z ^ 2 := by
  rw [← rise_add_rise, ← rise_add_rise, mul_add]
  refine add_le_add ?_ ?_
  · simpa using sum_rise_le (s := {()}) (w := fun _ => c) (y' := fun _ => y') (z' := fun _ => z') (by simpa using h)
  · simpa using sum_rise_le (s := {()}) (w := fun _ => c) (y' := fun _ => z') (z' := fun _ => y') (by simpa using k)

theorem dist_zero_le (one : rk (⊤ : α) = 1) (p : 0 < η) (h : rise 0 y ≤ η ^ 2) : dist y 0 ≤ y.mean + 2 * η := by
  have m := memLp_sub 0 y
  have i := (m.integrable one_le_two).const_mul η
  have := integral_mono (((m.integrable one_le_two).abs.const_mul η).fun_add i) (m.pos_part.integrable_sq.fun_add (integrable_const (η ^ 2)))
    fun q => show η * |q.1 - q.2| + η * (q.1 - q.2) ≤ max (q.1 - q.2) 0 ^ 2 + η ^ 2 by
      rcases le_total (q.1 - q.2) 0 with l | l
      · rw [abs_of_nonpos l, max_eq_right l]; nlinarith
      · rw [abs_of_nonneg l, max_eq_left l]; nlinarith [sq_nonneg (q.1 - q.2 - η)]
  rw [integral_add ((m.integrable one_le_two).abs.const_mul η) i, integral_add m.pos_part.integrable_sq (integrable_const _),
    integral_const_mul, integral_const_mul, ← Flag.dist_def, dist_comm, integral_sub (integrable_fst ..) (integrable_snd ..)] at this
  simp only [mean_fst, mean_snd, mean_zero, integral_const, joint_univ, one, one_smul] at this
  unfold rise at h; nlinarith

theorem score_truncation (b : ℝ) : Score fun x => max (min x b) (-b) := (Score.max _).comp (.min _)

def cut (b : ℝ) (y : GaussianFoundations.Flag α) : GaussianFoundations.Flag α := y.comp _ (score_truncation b)

theorem lawSupportedIn_cut (p : 0 ≤ b) (y : GaussianFoundations.Flag α) : (cut b y).LawSupportedIn (Icc (-b) b) :=
  lawSupportedIn_comp _ _ measurableSet_Icc fun x => by grind

theorem norm_cut_le (p : 0 ≤ b) (y : GaussianFoundations.Flag α) : ‖cut b y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  rw [cut, norm_comp_sq, norm_sq]
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) y.integrable_sq (.of_forall fun x => sq_le_sq.2 (by grind))

theorem d2_cut_le {B : ℝ} (h : ∫⁻ x, .ofReal (x ^ 4) ∂y.law ≤ .ofReal B) (p : 0 < b) (q : 0 ≤ η) (l : B ≤ (b * η) ^ 2) : d2 (cut b y) y ≤ η := by
  have : ∫ x, b ^ 2 * (max (min x b) (-b) - x) ^ 2 ∂y.law ≤ (b * η) ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => by positivity) (by fun_prop)]
    refine ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) (le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_)
      (h.trans (ENNReal.ofReal_le_ofReal l)))
    rw [← mul_pow, show x ^ 4 = (x ^ 2) ^ 2 by ring]
    obtain e | ⟨l, e⟩ | ⟨l, e⟩ : max (min x b) (-b) = x ∨ b ≤ x ∧ max (min x b) (-b) = b ∨ x ≤ -b ∧ max (min x b) (-b) = -b := by grind
    all_goals rw [e]; apply sq_le_sq' <;> nlinarith
  rw [integral_const_mul, ← d2_comp_sq y (score_truncation b), mul_pow] at this
  exact le_of_sq_le_sq (le_of_mul_le_mul_left this (by positivity)) q

section
variable (one : rk (⊤ : β) = rk (⊤ : α)) (p : 0 ≤ κ) (h : ∀ t, rk (y' t) ≤ rk (y t) + κ)
include one p h

theorem mean_le_of_rk (n : 0 ≤ b) (s : y.LawSupportedIn (Icc (-b) b)) (s' : y'.LawSupportedIn (Icc (-b) b)) : y'.mean ≤ y.mean + 2 * b * κ := by
  have i : Integrates ((Icc (-b) b).indicator fun _ => κ) (2 * b * κ) :=
    ⟨continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc, by
      rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith)]; simp [two_mul]⟩
  refine sub_le_iff_le_add'.1 ((y'.integrates_mean.sub y.integrates_mean).le i fun t => ?_)
  rw [one, sub_sub_sub_cancel_right, indicator_apply]
  split_ifs with m
  · linarith [h t]
  obtain l | l : t ≤ -b ∨ b < t := by grind
  · rw [top_le_iff.1 ((lawSupportedIn_Icc_iff.1 s).1.ge.trans (y.step_le l)), ← one]; linarith [Flag.rk_le_top (y' t)]
  · simp [(lawSupportedIn_Icc_iff.1 s').2 t l]

theorem rise_le_of_rk (n : 0 ≤ b) (s' : y'.LawSupportedIn (Icc (-b) b)) : rise y' 0 ≤ ‖y‖ ^ 2 + 2 * b ^ 2 * κ := by
  have m (x : ℝ) : max (min x b) 0 ^ 2 ∈ Icc (-b ^ 2) (b ^ 2) := ⟨by nlinarith [sq_nonneg (max (min x b) 0)], by gcongr; grind⟩
  have f : Score fun x => max (min x b) 0 ^ 2 :=
    .of_continuous (fun _ _ _ => by gcongr) (by fun_prop) 0 (b ^ 2) fun x => by simpa only [zero_mul, zero_add] using abs_le.2 (m x)
  have := mean_le_of_rk (y := y.comp _ f) (y' := y'.comp _ f) one p (fun t => by
    obtain e | e | ⟨a, e⟩ := f.cases t
    · simpa [comp_apply_bot _ f fun x => not_le.1 (e x)]
    · simpa [comp_apply_top _ f e, one]
    · simpa only [comp_apply _ f e] using h a) (sq_nonneg b) (lawSupportedIn_comp _ _ measurableSet_Icc m) (lawSupportedIn_comp _ _ measurableSet_Icc m)
  rw [mean_comp, mean_comp] at this
  rw [rise_zero, norm_sq]
  refine le_trans (integral_congr_ae (Filter.Eventually.mono s' fun x l => by simp [l.2])).le (this.trans (add_le_add_left ?_ _))
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) y.integrable_sq (.of_forall fun x => sq_le_sq.2 (by grind))

end

def Shrinks (c : ℝ) (f : Flag.Map α β) : Prop := ∀ a b, a ≤ b → c * (rk (f b) - rk (f a)) ≤ rk b - rk a

theorem excess_map_le_rank_sub (f : Flag.Map α β) (a b : α) : exc (f a) (f b) ≤ rk (f (a ⊔ b)) - rk (f b) := by
  rw [exc]; linarith [rk_mono (f.le_sup a b)]

namespace Shrinks
variable {f : Flag.Map α β}

theorem d2_sq (h : Shrinks c f) (p : 0 ≤ c) (y z : GaussianFoundations.Flag α) : c * d2 (y.map f) (z.map f) ^ 2 ≤ d2 y z ^ 2 :=
  have (a b : α) : c * exc (f a) (f b) ≤ exc a b := by grw [excess_map_le_rank_sub, h _ _ le_sup_right, exc]
  mul_l2Dist_sq_le_of_excess_le (fun _ _ => this ..) fun _ _ => this ..

theorem norm_sq (h : Shrinks c f) (p : 0 ≤ c) (y : GaussianFoundations.Flag α) : c * ‖y.map f‖ ^ 2 ≤ ‖y‖ ^ 2 := by simpa using h.d2_sq p y 0

variable (one : rk (⊤ : α) = 1) (one' : rk (⊤ : β) = 1)
include one one'

theorem le_norm_sq (h : Shrinks c f) (p : 0 ≤ c) (s : y.LawSupportedIn (Icc (-b) b)) : ‖y‖ ^ 2 ≤ c * ‖y.map f‖ ^ 2 + (1 - c) * b ^ 2 := by
  lift c to NNReal using p
  have l : c • (y.map f).law ≤ y.law := le_of_tail _ _ fun s t l => by simpa [mul_sub] using h _ _ (y.step_le l)
  have := integral_mono_measure (f := fun x => b ^ 2 - x ^ 2) l (Filter.Eventually.mono s fun x m => sub_nonneg.2 (sq_le_sq' m.1 m.2))
    ((integrable_const _).sub y.integrable_sq)
  rw [integral_smul_nnreal_measure] at this
  simp only [integral_sub (integrable_const _) (Flag.integrable_sq _), ← Flag.norm_sq, integral_const, law_univ, one, one',
    NNReal.smul_def, smul_eq_mul] at this
  linarith

theorem pair_le (h : Shrinks (1 - η ^ 2) f) (e : η ∈ Ioc 0 (1 / 2)) (p : 0 < b) (s : y.LawSupportedIn (Icc (-b) b)) {M : ℝ} (q : 0 < M) (l : ‖z‖ ≤ M) :
    pair y z ≤ pair (y.map f) (z.map f) + 2 * η * b * M := by
  have c : 3 / 4 ≤ 1 - η ^ 2 := by nlinarith [e.1, e.2]
  have n : 0 ≤ 1 - η ^ 2 := by linarith
  have r : 0 < η * b := mul_pos e.1 p
  have k : ‖z‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ z.norm_nonneg l 2
  have A := h.d2_sq n (M • y) ((η * b) • z)
  simp only [Flag.map_smul, Flag.d2_sq, Flag.norm_smul _ q.le, Flag.norm_smul _ r.le, pair_smul_left _ _ q.le, pair_smul_right _ _ r.le] at A
  have main : pair y z ≤ (1 - η ^ 2) * pair (y.map f) (z.map f) + η * b * M := le_of_mul_le_mul_left (by
    linarith [mul_le_mul_of_nonneg_left (h.le_norm_sq one one' n s) (sq_nonneg M), mul_le_mul_of_nonneg_left k (sq_nonneg (η * b)),
      mul_nonneg n (sq_nonneg (η * b * ‖z.map f‖))]) (mul_pos q r)
  have u : ‖z.map f‖ ≤ 2 * M := le_of_sq_le_sq (by nlinarith [h.norm_sq n z, sq_nonneg ‖z.map f‖]) (by linarith)
  have v : ‖y.map f‖ ≤ b := le_of_sq_le_sq (by
    rw [Flag.norm_sq]
    simpa [one'] using integral_mono_ae (y.map f).integrable_sq (integrable_const (b ^ 2))
      (Filter.Eventually.mono (s.map f) fun x m => sq_le_sq' m.1 m.2)) p.le
  have w := (abs_le.1 ((abs_pair_le (y.map f) (z.map f)).trans (mul_le_mul v u (Flag.norm_nonneg _) p.le))).1
  linarith [mul_le_mul_of_nonneg_left w (sq_nonneg η), mul_le_mul_of_nonneg_left e.2 (mul_pos q r).le]

end Shrinks

structure Labelled (b δ : ℝ) (V l X : GaussianFoundations.Flag α) : Prop where
  lawSupportedLabelled : X.LawSupportedIn (Icc (-b) b)
  norm : ‖X‖ ^ 2 ≤ 1 + δ
  box : 1 - δ ≤ pair X V
  blindNegLePairLabel : -δ ≤ pair X l

namespace Labelled
variable [CompleteSpace α] {V l X X' Λ : GaussianFoundations.Flag α} {δ : ℝ} (h : Labelled b δ V l X) (o : b * dist (V + Λ) 0 ≤ δ)
include h o

theorem pair_le : pair X Λ ≤ -1 + 2 * δ := by
  have := le_of_abs_le (Probes.abs_pair_sub h.lawSupportedLabelled (V + Λ) 0)
  rw [pair_zero_right] at this
  linarith [le_pair_add_right X V Λ, h.box]

theorem d2_sq_le (k : Labelled b δ V l X') (n : d2 l Λ ^ 2 ≤ 1 + δ) : d2 X X' ^ 2 ≤ 32 * δ := by
  have s := Existence.Flags.lawSupportedIn_Icc_add h.lawSupportedLabelled k.lawSupportedLabelled
  rw [← neg_add] at s
  have a := le_of_abs_le (Probes.abs_pair_sub s (V + Λ) 0)
  have c := le_of_abs_le (abs_pair_sub_le l Λ (X + X'))
  rw [pair_zero_right] at a
  rw [l.pair_comm, Λ.pair_comm] at c
  linarith [le_pair_add_right (X + X') V Λ, le_pair_add_left X X' V, le_pair_add_left X X' l, h.box, k.box, h.blindNegLePairLabel, k.blindNegLePairLabel, h.norm, k.norm,
    sq_nonneg (‖X + X'‖ - 2 * d2 l Λ), Flag.norm_add_sq X X', Flag.d2_sq X X']

end Labelled
end FiniteCoverTheory.Converse.Tubes
