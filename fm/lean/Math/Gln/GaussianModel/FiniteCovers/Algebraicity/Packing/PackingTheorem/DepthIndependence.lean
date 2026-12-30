import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.AuxiliaryCurveAveraging

noncomputable section
namespace FiniteCoverTheory.Pack
open GaussianFoundations GaussianFoundations.Flag Real Finset
variable {E T ι : Type*} [Lattice E] [BoundedOrder E] [RankLattice E] [CompleteSpace E] [Lattice T] [BoundedOrder T] [Fintype ι]
  {S S' F : ℕ → T} {η : ℝ} {n : ℕ}

structure Stair (η : ℝ) (S : ℕ → T) : Prop where
  anti : Antitone S
  top : S 0 = ⊤
  bot {a : ℕ} : 2 < η * a → S a = ⊥

def plus (S F : ℕ → T) (c : ℕ) : T := (range (c + 1)).sup fun a => S a ⊓ F (c - a)

theorem le_plus (f : F 0 = ⊤) (c) : S c ≤ plus S F c := le_sup_of_le (self_mem_range_succ c) (by simp [f])

theorem plus_anti (s : Antitone S) (f : Antitone F) : Antitone (plus S F) := fun c _ l => Finset.sup_le fun a _ =>
  le_sup_of_le (b := min a c) (by simp) (inf_le_inf (s (min_le_left ..)) (f (by omega)))

theorem Super.plus {ω : T → ℝ} (h : Super ω) (s : Antitone S) (f : Antitone F) (c k : ℕ) :
    ∑ a ∈ range (k + 1), ω (S a ⊓ F (c - a)) - ∑ a ∈ range k, ω (S (a + 1) ⊓ F (c - a)) ≤ ω ((range (k + 1)).sup fun a => S a ⊓ F (c - a)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := h (S (k + 1) ⊓ F (c - (k + 1))) ((range (k + 1)).sup fun a => S a ⊓ F (c - a))
    rw [show S (k + 1) ⊓ F (c - (k + 1)) ⊓ (range (k + 1)).sup (fun a => S a ⊓ F (c - a)) = S (k + 1) ⊓ F (c - k) from le_antisymm
      (inf_le_inf inf_le_left (Finset.sup_le fun a m => inf_le_of_right_le (f (by grind))))
      (le_inf (inf_le_inf_left _ (f (by omega))) (le_sup_of_le (self_mem_range_succ k) (inf_le_inf_right _ (s k.le_succ))))] at this
    rw [sum_range_succ _ (k + 1), sum_range_succ (fun a => ω (S (a + 1) ⊓ _)), range_add_one (n := k + 1), sup_insert]
    linarith

theorem sum_plus {J ν : T → ℝ} (mesh : Mesh η n) (h : ∀ s ≥ 0, Super fun A => J A - s * ν A) (J0 : J ⊥ = 0) (pos : ∀ A, 0 ≤ ν A)
    (s : Stair η S) (f : Stair η F) :
    letI V (S : ℕ → T) := ∑ a ∈ range n, η * (J (S (a + 1)) - η * (a + 1) * ν (S (a + 1)))
    V S + V F ≤ V (plus S F) + ∑ a ∈ range n, η * ∑ b ∈ range n, η * ν (S (a + 1) ⊓ F (b + 1)) := by
  let V (k) (S : ℕ → T) := ∑ a ∈ range k, η * (J (S (a + 1)) - η * (a + 1) * ν (S (a + 1)))
  let d (ω : T → ℝ) (c) := ∑ a ∈ range c, ω (S (a + 1) ⊓ F (c - a))
  have η0 := mesh.pos
  have key (k : ℕ) : V k S + V k F ≤ V k (plus S F) + η ^ 2 * ∑ c ∈ range k, d ν (c + 1) + η * d J k - η ^ 2 * (k + 1) * d ν k := by
    induction k with
    | zero => simp [V, d]
    | succ k ih =>
      have p := (h (η * (k + 1)) (by positivity)).plus s.anti f.anti (k + 1) (k + 1)
      rw [sum_range_succ, sum_range_succ' _ k, ← plus] at p
      simp only [s.top, f.top, Nat.sub_self, Nat.sub_zero, top_inf_eq, inf_top_eq, Nat.add_sub_add_right, sum_sub_distrib, ← mul_sum] at p
      simp only [V, sum_range_succ _ k, Nat.cast_succ] at ih ⊢
      simp only [d] at ih ⊢
      linear_combination ih + η * p
  have a : d J n = 0 := sum_eq_zero fun a l => by
    rcases lt_or_ge 2 (η * (a + 1 : ℕ)) with k | k
    · simp [s.bot k, J0]
    · simp [f.bot (a := n - a) (by rw [Nat.cast_sub (mem_range.1 l).le]; push_cast at k; linarith [mesh.eq]), J0]
  have b : ∑ c ∈ range n, d ν (c + 1) ≤ ∑ a ∈ range n, ∑ b ∈ range n, ν (S (a + 1) ⊓ F (b + 1)) := by
    refine le_of_eq_of_le (.trans ?_ (sum_range_diag_flip n fun a b => ν (S (a + 1) ⊓ F (b + 1))))
      (sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (range_mono (n.sub_le a)) fun _ _ _ => pos _)
    exact sum_congr rfl fun c _ => sum_congr rfl fun a l => by rw [Nat.succ_sub (mem_range_succ_iff.1 l)]
  have c : 0 ≤ d ν n := sum_nonneg fun _ _ => pos _
  change V n S + V n F ≤ V n _ + _
  simp only [← mul_sum]
  linear_combination key n + η * a + η ^ 2 * b + η ^ 2 * (n + 1) * c

namespace Setup
variable (P : Setup E T ι) {k w : ℝ}

def loss (k w : ℝ) (S : ℕ → T) : ℝ := ∑ a ∈ range P.n, P.η * P.slack k w (P.η * (a + 1)) (S (a + 1))

structure Fit (w : ℝ) (S : ℕ → T) : Prop extends Stair P.η S where
  depth : P.Depth w
  loss : P.loss 1 w S ≤ 100 * P.η

def beyond (A B : T) : ℝ := P.ν₀ (A ⊔ B) - P.ν₀ B

def ahead (S S' : ℕ → T) : ℝ := ∑ a ∈ range P.n, P.η * P.beyond (S (a + 1)) (S' (a + 1))

def nudge (k : ℝ) (a : ℕ) : T := P.j (((k - 1) • P.R) (P.η * a))

theorem beyond_triangle (A B C) : P.beyond A C ≤ P.beyond A B + P.beyond B C := by
  simp only [beyond]
  linarith [P.sub₀ (A ⊔ B) (B ⊔ C), P.term₀.mono (sup_le_sup le_sup_left le_sup_right : A ⊔ C ≤ A ⊔ B ⊔ (B ⊔ C)),
    P.term₀.mono (le_inf le_sup_right le_sup_left : B ≤ (A ⊔ B) ⊓ (B ⊔ C))]

theorem ahead_triangle (S S' S'' : ℕ → T) : P.ahead S S'' ≤ P.ahead S S' + P.ahead S' S'' := by
  simpa only [ahead, mul_add, sum_add_distrib] using P.mesh.sum_le fun a _ => P.beyond_triangle _ (S' (a + 1)) _

variable {P}

theorem Depth.ahead_le (h : P.Depth w) (hk : k ∈ Set.Ioc 0 2) (anti : Antitone S) (l : P.loss k w S ≤ 400 * P.η)
    (l' : P.loss k w S' ≤ 400 * P.η) {m : ℕ} (m0 : 0 < m) (mn : m ≤ P.n) : P.ahead S S' ≤ 2 * P.η * m + 1000 / m := by
  obtain ⟨r, e⟩ := exists_add_of_le mn
  have η0 := P.mesh.pos
  have one (A) := (P.term₀.mono (le_top (a := A))).trans_eq P.total
  let f (S : ℕ → T) (a : ℕ) := P.slack k w (P.η * (a + 1)) (S (a + 1)) + 7 * P.η
  let g (a) := P.ν₀ (S (a + 1))
  have pos (S a) (l : a < P.n) : 0 ≤ f S a := h.le_slack hk (P.mesh.mem l) _
  have sum {S} (l : P.loss k w S ≤ 400 * P.η) : ∑ a ∈ range P.n, f S a ≤ 500 := le_of_mul_le_mul_left (by
    rw [mul_sum]
    simp only [f, mul_add P.η (P.slack ..), sum_add_distrib, P.mesh.sum_const, loss] at l ⊢
    linarith) η0
  have a := sum l
  have b := sum l'
  rw [e, sum_range_add] at a
  rw [e, add_comm, sum_range_add] at b
  have a0 := sum_nonneg fun a (l : a ∈ range m) => pos S a (by grind)
  have b0 := sum_nonneg fun a (l : a ∈ range m) => pos S' (r + a) (by grind)
  have key := sum_le_sum fun a (l : a ∈ range r) => show
      P.η * m * (P.beyond (S (a + 1)) (S' (a + 1)) + g (m + a) - g a) ≤ f S (m + a) + f S' a by
    have s := P.mesh.mem (a := a) (by grind)
    have x := h.le_slack hk s (S (m + a + 1) ⊔ S' (a + 1))
    have y := h.le_slack hk (P.mesh.mem (a := m + a) (by grind)) (S (m + a + 1) ⊓ S' (a + 1))
    have z := h.super hk s.1 (S (m + a + 1)) (S' (a + 1))
    have t := P.beyond_triangle (S (a + 1)) (S (m + a + 1)) (S' (a + 1))
    simp only [f, g, slack, beyond, Nat.cast_add, sup_eq_left.2 (anti (by omega : a + 1 ≤ m + a + 1))] at x y z t ⊢
    linear_combination x + y + z + P.η * m * (t + P.sub₀ (S (m + a + 1)) (S' (a + 1)))
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_add_distrib] at key
  have c := sum_range_add g m r
  rw [add_comm m, sum_range_add] at c
  have d := sum_le_sum fun a (_ : a ∈ range m) => show P.beyond (S (r + a + 1)) (S' (r + a + 1)) + g a - g (r + a) ≤ 2 by
    simp only [beyond, g]
    linarith [one (S (r + a + 1) ⊔ S' (r + a + 1)), one (S (a + 1)), P.term₀.nonneg (S' (r + a + 1)), P.term₀.nonneg (S (r + a + 1))]
  rw [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at d
  rw [ahead, ← mul_sum, e, add_comm m, sum_range_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linear_combination key + a + b + a0 + b0 + P.η * m * (c + d)

theorem Fit.tight (h : P.Fit w S) {a} (l : a < P.n) : P.q (S (a + 1)) ≤ 138 * w := by
  have := single_le_sum (fun a l => mul_nonneg P.mesh.pos.le (h.depth.le_slack (k := 1) (by simp) (P.mesh.mem (mem_range.1 l)) (S (a + 1))))
    (mem_range.2 l)
  have k := h.loss
  simp only [mul_add P.η (P.slack ..), sum_add_distrib, P.mesh.sum_const, Setup.loss] at this k
  exact (h.depth.q_le (k := 1) (by simp) (P.mesh.mem l).1 (c := 128) (by nlinarith [P.mesh.pos])).trans_eq (by norm_num)

variable (P) (hk : k ∈ Set.Ioc 1 2)
include hk

theorem within_nudge : Within (k - 1) ((k - 1) • P.R) := by simpa using P.withinOne.smul (sub_nonneg.2 hk.1.le)

theorem stair_nudge : Stair P.η (P.nudge k) where
  anti _ _ l := P.term₀.copy.mono (Flag.antitone _ (by have := P.mesh.pos; gcongr))
  top := by simp [nudge, (P.within_nudge hk).top le_rfl, P.term₀.copy.top]
  bot l := by rw [nudge, (P.within_nudge hk).bot (by linarith [hk.2]), P.term₀.copy.bot]

theorem ahead_plus (s : Stair P.η S') : P.ahead S S' ≤ P.ahead (plus S (P.nudge k)) (plus S' (P.nudge k)) + (k - 1) := by
  have f := P.within_nudge hk
  have le (S : ℕ → T) := le_plus (S := S) (P.stair_nudge hk).top
  have a : P.ahead S (plus S (P.nudge k)) = 0 := by simp [ahead, beyond, le]
  have b := sum_plus (J := fun A => -P.ν₀ A) (ν := fun _ => 0) P.mesh (fun _ _ A B => by linarith [P.sub₀ A B]) (by simp [P.term₀.zero])
    (by simp) s (P.stair_nudge hk)
  have c := ((f.falls (by linarith [hk.2]) ⊤).riemann P.mesh).1
  rw [← f.meanOn_eq] at c
  have d : P.ahead (plus S' (P.nudge k)) S' ≤ k - 1 := by
    simp only [ahead, beyond, sup_eq_left.2 (le _ _), mul_zero, sub_zero, mul_neg, sum_neg_distrib, sum_const_zero, mul_sub, sum_sub_distrib,
      nudge, P.term₀.fresh, P.total, one_mul, top_inf_eq, meanOn_top, Nat.cast_succ] at b c ⊢
    linarith [f.mean_le P.term₀.one]
  linarith [P.ahead_triangle S (plus S (P.nudge k)) S', P.ahead_triangle (plus S (P.nudge k)) (plus S' (P.nudge k)) S']

variable {P}

theorem Depth.loss_plus (h : P.Depth w) {w' : ℝ} (s : P.Fit w' S) (l : ∀ a < P.n, letI A := S (a + 1); letI t := P.η * (a + 1)
      P.best 1 t + (k - 1) * P.ρ A ≤ P.root k w A + P.ends w A - t * P.ν₀ A + 2 * P.slack 1 w' t A + 20 * P.η) :
    P.loss k w (plus S (P.nudge k)) ≤ 400 * P.η := by
  have η0 := P.mesh.pos
  have k1 := sub_pos.2 hk.1
  have k2 : k ∈ Set.Ioc 0 2 := ⟨by linarith, hk.2⟩
  have k0 := k2.1
  have one := P.term₀.one
  have f := P.wkR (k := k - 1) ⟨k1.le, by linarith [hk.2]⟩
  have a := sum_plus P.mesh (fun _ => h.super k2) (by simp [root, ends, term, P.q_bot, P.term₀.bot, (P.terms _).bot]) P.term₀.nonneg
    s.toStair (P.stair_nudge hk)
  have b := P.mesh.sum_le fun a _ => show ∑ b ∈ range P.n, P.η * P.ν₀ (S (a + 1) ⊓ P.nudge k (b + 1)) ≤ (k - 1) * P.ρ (S (a + 1)) by
    rw [ρ, ← dot_smul k1]
    simpa [nudge, dot] using ((P.term₀.falls f (S (a + 1))).riemann P.mesh).1
  let R' := (k - 1) • P.R
  let g (t x) := (P.F x).meanOn (R' t) + tail (P.G 1 x) t - tail (P.G k x) t
  have c := P.mesh.sum_le fun a _ => show (letI A := P.nudge k (a + 1); letI t := P.η * (a + 1)
      k * P.R.meanOn (R' t) + ∑ x, P.ν x ⊤ * g t x + tail R' t + P.best k t ≤
      P.root k w A + P.ends w A - t * P.ν₀ A + R'.meanOn (R' t) + P.best 1 t + P.η) by
    simp only [nudge, P.term₀.fresh, P.total, meanOn_self, Nat.cast_succ, g, best, mul_sub, mul_add (P.ν _ ⊤), sum_sub_distrib, sum_add_distrib]
    linarith [h.fresh k2 (R' (P.η * (a + 1)))]
  have d := sum_le_sum fun x (_ : x ∈ univ) => mul_le_mul_of_nonneg_left (show (1 - k ^ 2) * ‖P.R‖ ^ 2 / 2 - 6 * P.η ≤
      ∑ a ∈ range P.n, P.η * g (P.η * (a + 1)) x by
    have p := ((P.wF3 x).riemann_pair one P.mesh f).2
    have q := ((P.wG (k := 1) (by simp) x).riemann_tail one P.mesh).2
    have r := ((P.wG ⟨k0.le, hk.2⟩ x).riemann_tail one P.mesh).1
    simp only [g, R', G, mul_sub, mul_add P.η (meanOn ..), sum_sub_distrib, sum_add_distrib, Flag.norm_add_sq, Flag.one_smul,
      pair_smul_right _ _ k0.le, pair_smul_right _ _ k1.le, Flag.norm_smul _ k0.le] at p q r ⊢
    linarith) ((P.terms x).nonneg ⊤)
  have e : ∑ x, P.ν x ⊤ * ∑ a ∈ range P.n, P.η * g (P.η * (a + 1)) x = ∑ a ∈ range P.n, P.η * ∑ x, P.ν x ⊤ * g (P.η * (a + 1)) x := by
    simp only [mul_sum, mul_left_comm P.η]; exact sum_comm
  rw [e, ← sum_mul] at d
  have p := (P.wR3.riemann_pair one P.mesh f).2
  have q := (f.riemann_tail one P.mesh).2
  have r := (f.riemann_pair one P.mesh f).1
  rw [pair_smul_right _ _ k1.le] at p
  have t := s.loss
  replace l := P.mesh.sum_le l
  have m : (k ^ 2 - 1) * ‖P.R‖ ^ 2 * (∑ x, P.ν x ⊤ - 1) ≤ 3 * 1 * P.η :=
    mul_le_mul_of_nonneg (mul_le_mul (by nlinarith only [hk.1, hk.2]) (by simpa using P.withinOne.norm_sq_le one) (sq_nonneg _) zero_le_three)
      (by linarith only [P.stable ⊤, P.total, h.σ_le, h.small, η0]) (mul_nonneg (by nlinarith only [hk.1]) (sq_nonneg _)) η0.le
  rw [show P.loss k w (plus S (P.nudge k)) = ∑ a ∈ range P.n, P.η * (P.best k (P.η * (a + 1)) - (P.root k w (plus S (P.nudge k) (a + 1)) +
    P.ends w (plus S (P.nudge k) (a + 1)) - P.η * (a + 1) * P.ν₀ (plus S (P.nudge k) (a + 1)))) from sum_congr rfl fun _ _ => by rw [slack]; ring]
  simp only [R', Setup.loss, pair_self, Flag.norm_smul _ k1.le, ← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul] at a b c d p q r t l ⊢
  linarith only [a, b, c, d, mul_le_mul_of_nonneg_left p k0.le, q, r, t, l, m, mul_le_mul_of_nonneg_left h.mass_le η0.le,
    mul_le_mul_of_nonneg_left hk.2 η0.le, congrArg (P.η * ·) P.mesh.eq, η0]

theorem Fit.loss_deep (s : P.Fit w S) : P.loss k w (plus S (P.nudge k)) ≤ 400 * P.η := s.depth.loss_plus hk s fun a l => by
  have h := s.depth
  have k1 := sub_pos.2 hk.1
  have b := P.term₀.term_add h.pos h.third (P.wkR (k := 1) (by simp)) (P.wkR (k := k - 1) ⟨k1.le, by linarith [hk.2]⟩) (S (a + 1))
  have c := h.le_slack (k := 1) (by simp) (P.mesh.mem l) (S (a + 1))
  rw [← Flag.add_smul _ zero_le_one k1.le, add_sub_cancel, dot_smul k1, P.total] at b
  simp only [slack, root, ρ] at c ⊢
  linarith [h.small, h.pos]

theorem Fit.loss_shallow (h : P.Depth w) (s : P.Fit (k * w) S) : P.loss k w (plus S (P.nudge k)) ≤ 400 * P.η := h.loss_plus hk s fun a l => by
  have w0 := h.pos
  have b := sum_le_sum fun x (_ : x ∈ univ) => (P.terms x).term_anti w0 (P.wF3 x) (lt_mul_left w0 hk.1) s.depth.third (S (a + 1))
  rw [sum_add_distrib, ← mul_sum, show 18 * (k * w) ^ 2 / w = 18 * k ^ 2 * w by field_simp] at b
  have c := s.depth.le_slack (k := 1) (by simp) (P.mesh.mem l) (S (a + 1))
  have d : P.ρ (S (a + 1)) - P.root 1 (k * w) (S (a + 1)) ≤ P.slack 1 (k * w) (P.η * (a + 1)) (S (a + 1)) + 7 * P.η := by
    linarith [s.depth.gain_le (k := 1) (by simp) (P.mesh.mem l) (S (a + 1)), s.tight l, s.depth.small, P.mesh.pos]
  have e := mul_le_mul_of_nonneg_left h.mul_mass_le (sq_nonneg k)
  have f := mul_le_mul_of_nonneg_left (show k ^ 2 ≤ 4 by nlinarith only [hk.1, hk.2]) w0.le
  replace c := mul_le_mul_of_nonneg_left hk.2 c
  replace d := mul_le_mul_of_nonneg_left d (sub_nonneg.2 hk.1.le)
  rw [P.root_mul (one_pos.trans hk.1) w0]
  simp only [slack, ends] at c d ⊢
  linarith [h.small]

theorem exists_stepDiscrepancy {I m : ℕ} (m0 : 0 < m) (mn : m ≤ P.n) (h : ∀ i ≤ I, ∃ S, P.Fit (k ^ i * w) S)
    (deep : 10 ^ 4 * (Fintype.card ι * P.n) ≤ P.η * k ^ I) : ∃ A : ℕ → T, (∀ a < P.n, P.q (A a) ≤ 138 * w) ∧
      ∑ a ∈ range P.n, P.η * ∑ x, stepDiscrepancy P.j (P.ν x) (P.G 1 x) (P.η * (a + 1)) (A a) ≤
        7 * (I * (2 * P.η * m + 1000 / m) + (k - 1)) + 140 * P.η := by
  choose! S h using h
  have k2 : k ∈ Set.Ioc 0 2 := ⟨one_pos.trans hk.1, hk.2⟩
  let U (i) := plus (S i) (P.nudge k)
  have key (i) (l : i ≤ I) : P.ahead (U 0) (U i) ≤ i * (2 * P.η * m + 1000 / m) ∧ P.ahead (U i) (U 0) ≤ i * (2 * P.η * m + 1000 / m) := by
    induction i with
    | zero => simp [ahead, beyond]
    | succ i ih =>
      have s := h i (by omega)
      have s' := h _ l
      rw [pow_succ', mul_assoc] at s'
      have a := s.depth.ahead_le k2 (plus_anti s.anti (P.stair_nudge hk).anti) (s.loss_deep hk) (s'.loss_shallow hk s.depth) m0 mn
      have b := s.depth.ahead_le k2 (plus_anti s'.anti (P.stair_nudge hk).anti) (s'.loss_shallow hk s.depth) (s.loss_deep hk) m0 mn
      obtain ⟨c, d⟩ := ih (by omega)
      push_cast
      constructor <;> linarith [P.ahead_triangle (U 0) (U i) (U (i + 1)), P.ahead_triangle (U (i + 1)) (U i) (U 0)]
  have s := h 0 I.zero_le
  have s' := h I le_rfl
  rw [pow_zero, one_mul] at s
  refine ⟨fun a => S 0 (a + 1), fun _ => s.tight, (P.mesh.sum_le (g := fun a => P.slack 1 (k ^ I * w) (P.η * (a + 1)) (S I (a + 1)) +
    4 * P.beyond (S 0 (a + 1)) (S I (a + 1)) + 3 * P.beyond (S I (a + 1)) (S 0 (a + 1)) + 10 * P.η) fun a l => ?_).trans ?_⟩
  · have w0 := s.depth.pos
    have ht := s'.depth
    have qA := s.tight l
    have qB := s'.tight l
    have hs := P.mesh.mem l
    have b := s.depth.liouville ht (le_mul_of_one_le_left w0.le (one_le_pow₀ hk.1.le)) (by linear_combination w * deep) qA
    dsimp only
    generalize S 0 (a + 1) = A, S I (a + 1) = B, P.η * (a + 1) = y, k ^ I * w = t at b qA qB hs ht ⊢
    have f := P.wG (k := 1) (by simp)
    have c := sum_le_sum fun x (_ : x ∈ univ) => add_le_add ((P.terms x).term_mono ht.pos ht.third (f x) (le_sup_left : B ≤ B ⊔ A))
      ((P.terms x).term_sub ht.pos ht.third (f x) (le_sup_right : A ≤ B ⊔ A))
    have d := mul_le_mul_of_nonneg hs.2 (sub_le_sub_right (P.term₀.mono (le_sup_left : A ≤ A ⊔ B)) (P.ν₀ B)) hs.1
      (sub_nonneg.2 (P.term₀.mono le_sup_right))
    rw [q] at qA
    simp only [stepDiscrepancy, slack, best, beyond, sum_add_distrib, sum_sub_distrib, ← mul_sum] at c ⊢
    linarith [ht.ends_le (k := 1) (by simp) B, ht.root_le (k := 1) (by simp) B, P.stable (B ⊔ A), ht.σ_le, ht.small, s.depth.small,
      ht.mul_mass_le, mul_le_mul_of_nonneg_left (P.stable A) hs.1, mul_le_mul_of_nonneg_right hs.2 P.σ_nonneg]
  · have a := (P.ahead_plus hk (S := S 0) s'.toStair).trans (add_le_add_left (key I le_rfl).1 _)
    have b := (P.ahead_plus hk (S := S I) s.toStair).trans (add_le_add_left (key I le_rfl).2 _)
    have c := s'.loss
    simp only [ahead, Setup.loss, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at a b c ⊢
    linarith [congrArg (P.η * ·) P.mesh.eq]

end Setup
end FiniteCoverTheory.Pack
