import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Basic
import Gln.GaussianModel.Foundations.Motives.Reductions.Reductions

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Surf
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Graphs GaussianFoundations.Places GaussianFoundations.Sheaf MeasureTheory Set Filter Topology

variable {L : Lin} [World L] [Sheaves L] [Places L] {v : L.Place} {d b : ℝ} {X X' Y Y' : L.Sub Unit}

def ex (v : L.Place) (d : ℝ) (X Y : L.Sub Unit) : ℝ := if 0 < d then exc (redAt v d X) (redAt v d Y) else exc (val v X) (val v Y)

theorem ex_zero : ex v 0 X Y = exc (val v X) (val v Y) := ite_eq_right (lt_irrefl _)
theorem ex_pos (p : 0 < d) : ex v d X Y = exc (redAt v d X) (redAt v d Y) := ite_eq_left p

theorem exists_spec (v : L.Place) (d) : ∃ (L' : Lin) (_ : Ranked L') (r : Spec L L'), ∀ X Y, ex v d X Y = exc (r X) (r Y) := by
  by_cases p : 0 < d
  exacts [⟨_, _, redAt v d, fun _ _ => ite_eq_left p⟩, ⟨_, _, val v, fun _ _ => ite_eq_right p⟩]

section
variable (v d X X' Y Y')

@[simp] theorem ex_nonneg : 0 ≤ ex v d X Y := by obtain ⟨_, _, r, e⟩ := exists_spec v d; simp [e]
theorem ex_le_excess : ex v d X Y ≤ exc X Y := by obtain ⟨_, _, r, e⟩ := exists_spec v d; exact e .. ▸ r.excess_spec_le X Y
theorem ex_triangle : ex v d X Y ≤ ex v d X X' + ex v d X' Y := by obtain ⟨_, _, r, e⟩ := exists_spec v d; simp only [e, excess_triangle₄]
theorem ex_swap : ex v d Y X = ex v d X Y + rk Y - rk X := by obtain ⟨_, _, r, e⟩ := exists_spec v d; rw [e, e, excess_swap₂, r.rk_eq, r.rk_eq]

theorem ex_inf_le : ex v d X (Y ⊓ Y') ≤ ex v d X Y + ex v d X Y' + (exc Y Y' - ex v d Y Y') := by
  obtain ⟨_, _, r, e⟩ := exists_spec v d
  simp only [e]
  linarith [excess_triangle₄ (r X) (r Y ⊓ r Y') (r (Y ⊓ Y')), excess_inf_le₂ (r X) (r Y) (r Y'), excess_of_ge₂ (r.inf_le Y Y'), excess_eq_rank_sub_rank_inf₂ Y Y',
    excess_eq_rank_sub_rank_inf₂ (r Y) (r Y'), r.rk_eq Y, r.rk_eq (Y ⊓ Y')]

end

theorem ex_of_le (l : X ≤ Y) : ex v d X Y = 0 := le_antisymm (excess_eq_zero₂.2 l ▸ ex_le_excess ..) (ex_nonneg ..)

theorem ex_mono_left (l : X ≤ X') : ex v d X Y ≤ ex v d X' Y := by simpa [ex_of_le l] using ex_triangle v d X X' Y

theorem ex_mono_right (l : Y' ≤ Y) : ex v d X Y ≤ ex v d X Y' := by simpa [ex_of_le l] using ex_triangle v d X Y' Y

def FiniteAt (v : L.Place) (X Y : L.Sub Unit) : Prop := ∀ ε > 0, ∃ b, exc X Y - excessAtDepth X Y v b ≤ ε

theorem FiniteAt.of_near (h : ∀ ε > 0, ∃ X' Y', dist X X' < ε ∧ dist Y Y' < ε ∧ FiniteAt v X' Y') : FiniteAt v X Y := fun ε ε0 => by
  obtain ⟨X', Y', x, y, f⟩ := h (ε / 4) (by positivity)
  refine (f _ (half_pos ε0)).imp fun b k => ?_
  rw [dist_eq_excess_add_excess] at x y
  linarith [excessAtDepth_le X' Y' X Y v b, excess_triangle₄ X X' Y, excess_triangle₄ X' Y' Y]

theorem ae_finiteAt {S : Set (L.Sub Unit)} (s : TopologicalSpace.IsSeparable S) : ∀ᵐ v, ∀ X ∈ S, ∀ Y ∈ S, FiniteAt v X Y := by
  obtain ⟨c, cc, dense⟩ := s
  have := cc.to_subtype
  choose B b near using fun x : c × ℕ => (Degrees.dense (L := L) (ι := Unit)).exists_dist_lt x.1.1 (Nat.one_div_pos_of_nat (n := x.2))
  filter_upwards [ae_all_iff.2 fun x => ae_all_iff.2 fun y => ae_tendsto_tail (sheaf (B x) ⊔ sheaf (B y))] with v t X mX Y mY
  refine .of_near fun ε ε0 => ?_
  have k {X} (m : X ∈ S) : ∃ x, dist X (B x) < ε := by
    obtain ⟨x, m, l⟩ := Metric.mem_closure_iff.1 (dense m) _ (half_pos ε0)
    obtain ⟨n, l'⟩ := exists_nat_one_div_lt (half_pos ε0)
    exact ⟨(⟨x, m⟩, n), by linarith [near (⟨x, m⟩, n), dist_triangle X x (B (⟨x, m⟩, n))]⟩
  obtain ⟨x, l⟩ := k mX
  obtain ⟨y, l'⟩ := k mY
  refine ⟨_, _, l, l', fun δ δ0 => ((t x y).eventually (ge_mem_nhds (lt_add_of_pos_right _ δ0))).exists.imp fun a h => ?_⟩
  rw [sheafCorank, Hom.map_sup, sat_sheaf (b x), sat_sheaf (b y)] at h
  rw [excAt_eq (b x) (b y), exc]; linarith

section
variable (r : RegularPlace v)
include r

theorem excTo_eq_ex (p : 0 < d) (X Y : L.Sub Unit) : excessUpToDepth X Y v d = d * ex v d X Y := by
  rw [SlidingFunctions.Curves.excTo_eq_locDist X Y v p.le, r.locDist_eq p, ex_pos p, dist_eq_two_mul_excess, Spec.rk_eq, Spec.rk_eq]; ring

theorem ex_eq_integral (p : 0 < d) (X Y : L.Sub Unit) : ex v d X Y = ∫ x in Ioc 0 1, excessAtDepth X Y v (d * x) :=
  mul_left_cancel₀ p.ne' (by rw [← excessUpToDepth_mul X Y v p, mul_one, excTo_eq_ex r p])

theorem ex_mono (l : d ≤ b) (X Y : L.Sub Unit) : ex v d X Y ≤ ex v b X Y := by
  by_cases p : 0 < d
  · have i {c : ℝ} (p : 0 < c) : IntegrableOn (fun x => excessAtDepth X Y v (c * x)) (Ioc 0 1) :=
      (((monotone_excAt X Y v).comp (monotone_mul_left_of_nonneg p.le)).intervalIntegrable (a := 0) (b := 1)).1
    rw [ex_eq_integral r p, ex_eq_integral r (p.trans_le l)]
    exact setIntegral_mono_on (i p) (i (p.trans_le l)) measurableSet_Ioc fun x m => monotone_excAt X Y v (mul_le_mul_of_nonneg_right l m.1.le)
  · rw [ex, ex, ite_eq_right p]; split
    · simpa [exc] using r.rk_val_sup_le ‹_› X Y
    · rfl

theorem hensel (p : 0 < d) (q : 0 < b) (X' X Y : L.Sub Unit) :
    d * ex v d (X' ⊓ Y) (X ⊓ Y) ≤ (d + b) * ex v (d + b) X' X + d * (exc X Y - excessAtDepth X Y v b) := by
  have s := add_pos p q
  have low : IsLayer (d + b) 0 d := .lower p (by linarith)
  have high : IsLayer (d + b) d b := ⟨p.le, q, le_rfl⟩
  set R := redAt v (d + b)
  have h₁ := (layerAt v low).mono (R.inf_le X Y)
  have h₂ := mul_excess_layerAt_le v low (R (X' ⊓ Y)) (R X ⊓ R Y)
  have h₃ := (excess_mono₃ (R.inf_le X' Y) le_rfl).trans (excess_inf_right_le (R X') (R X) (R Y))
  have h₄ := rk_layerAt v low (R X ⊓ R Y)
  have h₅ := rk_layerAt v high (R X ⊓ R Y)
  have pow (Q : (Loc v (d + b)).Sub Unit) : Q.pow Unit = Q := by ext; simp
  rw [layerAt_inf v high _ (by simp [twistAt_eq_bot s le_rfl])] at h₅
  simp only [R, layerAt_redAt, pow, twistAt_eq_bot s le_rfl, twistAt_eq_top s le_rfl, inf_bot_eq, inf_top_eq, rk_bot, zero_add] at h₁ h₂ h₃ h₄ h₅
  have h₆ : d * excessAtDepth X Y v b ≤ excessUpToDepth X Y v (d + b) - excessUpToDepth X Y v b := by
    rw [excessUpToDepth, excessUpToDepth, ← intervalIntegral.integral_of_le s.le, ← intervalIntegral.integral_of_le q.le,
      intervalIntegral.integral_interval_sub_left (monotone_excAt X Y v).intervalIntegrable (monotone_excAt X Y v).intervalIntegrable]
    simpa using intervalIntegral.integral_mono_on (μ := volume) (le_add_of_nonneg_left p.le) intervalIntegrable_const
      (monotone_excAt X Y v).intervalIntegrable fun x (m : x ∈ Icc b (d + b)) => monotone_excAt X Y v m.1
  rw [excTo_eq_ex r s, excTo_eq_ex r q, ex_pos s, ex_pos q, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq, Spec.rk_eq] at h₆
  have h₇ := excess_triangle₄ (redAt v d (X' ⊓ Y)) (layerAt v low (redAt v _ X ⊓ redAt v _ Y)) (redAt v d (X ⊓ Y))
  rw [excess_of_ge₂ h₁, Spec.rk_eq] at h₇
  rw [ex_pos p, ex_pos s, excess_eq_rank_sub_rank_inf₂ X Y]
  linarith [mul_le_mul_of_nonneg_left h₇ p.le, mul_le_mul_of_nonneg_left h₃ s.le]

end

structure Near (v : L.Place) (A : ℝ → L.Sub Unit) (X : L.Sub Unit) : Prop where
  rk_eq (ξ) : rk (A ξ) = rk X
  tendsto (d : ℝ) : Tendsto (fun ξ => ex v d (A ξ) X) atTop (𝓝 0)

variable {A B : ℝ → L.Sub Unit}

theorem Near.const (X : L.Sub Unit) : Near v (fun _ => X) X := ⟨fun _ => rfl, by simp [ex_of_le]⟩

theorem Near.tendsto_ex (h : Near v A X) (k : Near v B Y) (d) : Tendsto (fun ξ => ex v d (A ξ) (B ξ)) atTop (𝓝 (ex v d X Y)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun ξ => ?_) (by simpa using (h.tendsto d).add (k.tendsto d)))
  have := ex_swap v d (A ξ) X; have := ex_swap v d (B ξ) Y; have := h.rk_eq ξ; have := k.rk_eq ξ
  rw [Real.dist_eq, abs_le]; constructor
  · linarith [ex_triangle v d X (A ξ) Y, ex_triangle v d (A ξ) (B ξ) Y]
  · linarith [ex_triangle v d (A ξ) X (B ξ), ex_triangle v d X Y (B ξ)]

theorem Near.of_le (r : RegularPlace v) (e : ∀ ξ, rk (A ξ) = rk X) (h : ∀ d > 0, ∀ ε > 0, ∀ᶠ ξ in atTop, ex v d (A ξ) X ≤ ε) : Near v A X :=
  ⟨e, fun d => tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (ex_nonneg ..), fun ε ε0 =>
    (h (max d 1) (by positivity) _ (half_pos ε0)).mono fun _ k => ((ex_mono r (le_max_left ..) ..).trans k).trans_lt (half_lt_self ε0)⟩⟩

theorem Near.inf (h : Near v A X) (r : RegularPlace v) (f : FiniteAt v X Y) (e : ∀ ξ, rk (B ξ) = rk (X ⊓ Y)) (l : ∀ ξ, B ξ ≤ A ξ ⊓ Y) :
    Near v B (X ⊓ Y) := .of_le r e fun d d0 ε ε0 => by
  obtain ⟨b, k⟩ := f _ (half_pos ε0)
  have t := (h.tendsto (d + max b 1)).const_mul (d + max b 1)
  filter_upwards [t.eventually (ge_mem_nhds (show _ < d * (ε / 2) by rw [mul_zero]; positivity))] with ξ small
  refine (ex_mono_left (l ξ)).trans (le_of_mul_le_mul_left ((hensel r (b := max b 1) d0 (by positivity) (A ξ) X Y).trans ?_) d0)
  nlinarith [monotone_excAt X Y v (le_max_left b 1)]

theorem of_pieces {Q : ℝ → ℝ → Prop} {a b δ : ℝ} (δ0 : 0 < δ) (l : a ≤ b) (short : ∀ x y, a ≤ x → x ≤ y → y ≤ b → y - x ≤ δ → Q x y)
    (step : ∀ x y, a ≤ x → x ≤ y → y ≤ b → Q a x → Q x y → Q a y) : Q a b := by
  obtain ⟨n, k⟩ := Archimedean.arch (b - a) δ0
  suffices ∀ n : ℕ, Q a (min b (a + n • δ)) by simpa only [min_eq_left (sub_le_iff_le_add'.1 k)] using this n
  intro n
  induction n with
  | zero => simpa [l] using short a a le_rfl le_rfl l (by simpa using δ0.le)
  | succ n ih =>
    have x : a ≤ min b (a + n • δ) := le_min l (le_add_of_nonneg_right (by positivity))
    have y : min b (a + n • δ) ≤ min b (a + (n + 1) • δ) := min_le_min_left _ (by rw [succ_nsmul]; linarith)
    exact step _ _ x y (min_le_left ..) ih (short _ _ x y (min_le_left ..) (by rw [succ_nsmul]; generalize n • δ = t; grind))

end FiniteCoverTheory.DivisibilityMarkings.Surf
