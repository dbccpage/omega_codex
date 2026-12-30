import Gln.GaussianModel.FiniteCovers.Converse.Tubes.InfinitePlace

noncomputable section
namespace FiniteCoverTheory.Converse.Tubes
open GaussianFoundations GaussianFoundations.Motives MeasureTheory Set Metric
open GaussianFoundations.Rules (IsOpenProfile mass)

structure Grid (J : ℕ) (x η : ℝ) where
  (e step : ℂ)
  unit : ‖e‖ = 1
  one_le : 1 ≤ x
  pos : 0 < η
  small : J * η ≤ 1 / 2
  short : J * ‖step‖ ≤ 1 / 20

namespace Grid
variable {J k i : ℕ} {x η : ℝ} (g : Grid J x η) {s : ℂ}

def centre (k : ℕ) : ℂ := 1 / 4 + (k / 25 / x : ℝ) * g.e

def strip (k i : ℕ) : Set ℂ := rect g.e (g.centre k + i * g.step) ((1 + i * η) / 100 / x) ((1 + i * η) / 100)

def periods : Set ℂ := rect g.e g.step (η / 100 / x) (η / 100)

include g in
theorem x_pos : 0 < x := one_pos.trans_le g.one_le

include g in
theorem mul_mem (l : i ≤ J) : i * η ∈ Icc 0 (1 / 2) := have := g.pos; ⟨by positivity, le_trans (by gcongr) g.small⟩

theorem strip_subset (l : i ≤ J) : g.strip k i ⊆ rect g.e (g.centre k + i * g.step) (1 / 50 / x) (1 / 50) :=
  have : (1 + i * η) / 100 ≤ 1 / 50 := by linarith [(g.mul_mem l).2]
  rect_mono (div_le_div_of_nonneg_right this g.x_pos.le) this

theorem norm_lt (h : k < x) (l : i ≤ J) (m : s ∈ g.strip k i) : ‖s - 1 / 4‖ < 1 / 4 := by
  have p := g.x_pos
  have a := norm_sub_lt g.unit (g.strip_subset l m)
  have b : ‖i * g.step‖ ≤ 1 / 20 := le_trans (by rw [norm_mul, Complex.norm_natCast]; gcongr) g.short
  have c : ‖(k / 25 / x : ℝ) * g.e‖ ≤ 1 / 25 := by
    rw [norm_mul, g.unit, mul_one, Complex.norm_of_nonneg (by positivity), div_le_iff₀ p]; linarith
  rw [show s - 1 / 4 = s - (g.centre k + i * g.step) + i * g.step + (k / 25 / x : ℝ) * g.e by rw [centre]; ring]
  exact norm_add₃_le.trans_lt (by linarith [div_le_self (a := (1 / 50 : ℝ)) (by norm_num) g.one_le])

theorem subset_ball (h : k < x) (l : i ≤ J) : g.strip k i ⊆ ball 0 1 := fun s m => mem_ball_zero_iff.2 (by
  linarith [g.norm_lt h l m, norm_sub_norm_le s (1 / 4), show ‖(1 / 4 : ℂ)‖ = 1 / 4 by simp])

theorem add_mem {r} (m : s ∈ g.strip k i) (n : r ∈ g.periods) : s + r ∈ g.strip k (i + 1) := by
  convert add_mem_rect m n using 1; unfold strip; push_cast; congr 1 <;> ring

section
variable {Z : Flow} {Λ : Local Z} (G : Λ.Gauss) {T : Set Z}

theorem isPiece (h : k < x) (l : i ≤ J) : IsPiece (above G (g.strip k i)) := ⟨isOpen_above G isOpen_rect, above_subset fun s m => by
  have := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (g.norm_lt h l m))
  rw [Complex.sub_re, show (1 / 4 : ℂ).re = 1 / 4 by simp] at this; constructor <;> linarith⟩

theorem disjoint {k' : ℕ} (h : k < x) (h' : k' < x) (l : i ≤ J) (n : k ≠ k') : Disjoint (above G (g.strip k i)) (above G (g.strip k' i)) := by
  refine disjoint_left.2 fun z ⟨s, a, b⟩ ⟨s', a', b'⟩ => n ?_
  have u := abs_lt.1 ((Complex.abs_im_le_norm s).trans_lt (mem_ball_zero_iff.1 (g.subset_ball h l a)))
  have u' := abs_lt.1 ((Complex.abs_im_le_norm s').trans_lt (mem_ball_zero_iff.1 (g.subset_ball h' l a')))
  have := Real.pi_gt_three
  obtain rfl := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith) (by linarith) (by linarith) (by linarith) (b.trans b'.symm)
  have key {k k'} (a : s ∈ g.strip k i) (a' : s ∈ g.strip k' i) : k < k' + 1 := by
    have a := g.strip_subset l a
    have a' := g.strip_subset l a'
    rw [centre, add_right_comm, mem_rect_add g.unit, abs_lt] at a a'
    have : (k : ℝ) / 25 / x < (k' + 1) / 25 / x := by linear_combination a.1.1 + a'.1.2
    rw [div_lt_div_iff_of_pos_right g.x_pos] at this
    exact_mod_cast show (k : ℝ) < k' + 1 by linarith
  have := key a a'; have := key a' a; lia

variable {G}

theorem mass_eq {F : Leaf G} (t : F.IsTube T) (h : k < x) (l : i ≤ J) (c : ℝ) :
    mass (constIndicatorProfile (c * x) (T ∩ above G (g.strip k i))) = c * (1 + i * η) ^ 2 * size G T / 2500 := by
  have := g.x_pos; have := g.pos
  rw [Marks.mass_constIndicatorProfile (t.isOpen.inter (g.isPiece G h l).isOpen), t.volume_eq (A := g.strip k i) isOpen_rect (g.subset_ball h l), strip,
    volume_rect g.unit (by positivity) (by positivity)]
  field

theorem mass_mem {F : Leaf G} (t : F.IsTube T) (h : k < x) (l : i ≤ J) {c : ℝ} (m : c ∈ Icc (1 / 2) 1) :
    mass (constIndicatorProfile (c * x) (T ∩ above G (g.strip k i))) ∈ Icc (size G T / 5000) (1 / 2) := by
  have ⟨a, b⟩ := g.mul_mem l
  have u : (1 + i * η) ^ 2 ∈ Icc 1 4 := ⟨by nlinarith, by nlinarith⟩
  have w : c * (1 + i * η) ^ 2 ∈ Icc (1 / 2) 4 := ⟨by nlinarith [u.1, m.1], by nlinarith [u.1, u.2, m.2]⟩
  rw [g.mass_eq t h l]
  constructor <;> nlinarith [w.1, w.2, size_nonneg (G := G) T, size_le (G := G) T]

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {S : Scene L Z} {v : L.Place} {t : ℝ} {T : Set Z} {F : Leaf S.gauss}

theorem kernelReduction_slab_strip_le (r : RegularPlace v) (loc : S.c.IsLocal v (S.c.κ v)) (per : ∀ z ∈ S.c.stab v, z ∈ S.gauss.H → ∃ s, z = F.j s) (p : 0 < t)
    (big : .ofReal t < S.c.κ v (above S.gauss g.periods)) (tube : F.IsTube T) (h : k < x) (l : i ≤ J) :
    kernelReduction S v (η * x * t) (constIndicatorProfile x (T ∩ above S.gauss (g.strip k i))) ≤
      kernelReduction S v (η * x * t) (constIndicatorProfile ((1 - J * η) * x) (T ∩ above S.gauss (g.strip k 0))) := by
  have px := g.x_pos; have := g.pos
  have ⟨a, b⟩ := g.mul_mem le_rfl
  have : 0 < 1 - J * η := by linarith
  have piece {i} (l : i ≤ J) := (g.isPiece S.gauss h l).inter tube.isOpen
  have o := (piece J.zero_le).profile (h := (1 - J * η) * x) (by positivity)
  have o' {i} (l : i ≤ J) := ((piece l).profile (h := (1 - J * η + i * η) * x) (by positivity)).profile
  have chain : S.c.Vanishes (constIndicatorProfile ((1 - J * η + i * η) * x) (T ∩ above S.gauss (g.strip k i)))
      (constIndicatorProfile ((1 - J * η) * x) (T ∩ above S.gauss (g.strip k 0))) v (η * x * t) := by
    induction i with
    | zero => exact .refl o.profile (o' l) (by simp)
    | succ i ih =>
      have l' : i ≤ J := by lia
      refine .trans (vanishes loc (piece l') (piece l) (isOpen_above _ isOpen_rect) (fun z ⟨m, s, a, b⟩ y ⟨s', a', b'⟩ c => ⟨?_, _, g.add_mem a a', ?_⟩)
        (by positivity) (by positivity) (by push_cast; linarith) p.le big) (ih l') o.profile (o' l') (o' l)
      · obtain ⟨u, rfl⟩ := per y c (mem_of_exp b'); exact tube.mul u m
      · rw [S.gauss.mul _ (mem_of_exp b), Complex.exp_add, b, b']
  exact Tubes.kernelReduction_le_of_vanishes r (by positivity) ((piece l).profile px.le) o (by simpa using (g.mass_mem tube h l (c := 1) (by norm_num)).2)
    (g.mass_mem tube h J.zero_le ⟨by linarith, by linarith⟩).2 (chain.mono o.profile (o' l) o.profile ((piece l).profile px.le).profile le_rfl
      fun _ => indicator_le_indicator (mul_le_of_le_one_left px.le (by linarith [show i * η ≤ J * η by gcongr])))

end Grid

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Scene L Z)

theorem exists_place {e c : ℂ} {a x : ℝ} (u : ‖e‖ = 1) (p : 0 < a) (one : 1 ≤ x) {Q : L.Place → Prop} (good : ∀ᵐ v, Q v) {f : L.Place → ℝ}
    (i : Integrable f) (n : 0 ≤ᵐ[volume] f) (big : .ofReal (5 * ∫ v, f v) < S.c.κTotal (above S.gauss (rect e c a a))) :
    ∃ step ∈ closedBall c (2 * a), ∃ v, Q v ∧ .ofReal (f v / x) < S.c.κ v (above S.gauss (rect e step (a / x) a)) := by
  by_contra! h
  have px : 0 < x := by linarith
  have up : (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith [Nat.ceil_lt_add_one px.le]
  let I := Finset.Icc (-⌈x⌉₊ : ℤ) ⌈x⌉₊
  have cover : above S.gauss (rect e c a a) ⊆ ⋃ m ∈ I, above S.gauss (rect e (c + (m * (a / x) : ℝ) * e) (a / x) a) := fun z ⟨s, m, k⟩ => by
    have q := div_pos p px
    have b : |((s - c) / e).re / (a / x)| ≤ ⌈x⌉₊ := by
      grw [abs_div, abs_of_pos q, m.1.le, ← Nat.le_ceil]; exact le_of_eq (by field)
    refine mem_biUnion (x := ⌊((s - c) / e).re / (a / x)⌋) (Finset.mem_Icc.2 ⟨Int.le_floor.2 (by simpa using neg_le_of_abs_le b),
      Int.cast_le.1 ((Int.floor_le _).trans (by simpa using le_of_abs_le b))⟩) ⟨s, (mem_rect_add u).2 ⟨?_, m.2⟩, k⟩
    rw [abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ q)]; exact Int.sub_floor_div_mul_lt _ q
  refine big.not_ge ((measure_mono cover).trans ((measure_biUnion_finset_le ..).trans
    ((Finset.sum_le_card_nsmul _ _ (.ofReal (∫ v, f v / x)) fun m l => ?_).trans ?_)))
  · rw [Crossings.total_apply _ (isOpen_above _ isOpen_rect).measurableSet,
      ofReal_integral_eq_lintegral_ofReal (i.div_const x) (n.mono fun _ k => div_nonneg k px.le)]
    refine lintegral_mono_ae (good.mono (h _ ?_))
    have : |(m : ℝ)| ≤ ⌈x⌉₊ := by exact_mod_cast abs_le.2 (Finset.mem_Icc.1 l)
    grw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, u, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos p px), this, up]
    exact le_of_eq (by field)
  rw [← ENNReal.ofReal_nsmul, integral_div, show I.card = 2 * ⌈x⌉₊ + 1 by simp only [I, Int.card_Icc]; lia, nsmul_eq_mul, ← mul_div_assoc]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ px).2 ?_)
  push_cast; nlinarith [integral_nonneg_of_ae n]

end FiniteCoverTheory.Converse.Tubes
