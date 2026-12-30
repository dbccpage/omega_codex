import Gln.GaussianModel.MaassForms.Variety.Hull.SourceKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Grand.Base
open GaussianFoundations Maass Filter Topology Finset MeasureTheory

variable {α P : Type*} [Lattice α] [OrderBot α] [RankLattice α] {p : Set α} {A N S S' X Y : α} {g d : α → ℝ} {μ s t t' : ℝ} {l : Filter P} {a : P → α}

structure IsStep (p : Set α) (A : α) (t : ℝ) (S : α) : Prop where
  mem : S ∈ p
  le {X : α} : X ∈ p → exc S A - t * rk S ≤ exc X A - t * rk X

structure IsConvex (p : Set α) (μ : ℝ) (g : α → ℝ) : Prop where
  nonneg : 0 ≤ μ
  sup_inf {X Y : α} : X ∈ p → Y ∈ p → g (X ⊔ Y) + g (X ⊓ Y) ≤ g X + g Y
  le_add {X Y : α} : X ∈ p → Y ∈ p → g X ≤ g Y + μ * dist X Y

structure Samples (p : Set α) (A : α) (l : Filter P) (a : P → α) : Prop where
  mem : ∀ᶠ y in l, a y ∈ p ∧ rk (a y) = rk A
  tendsto {X : α} : X ∈ p → Tendsto (fun y => exc X (a y)) l (𝓝 (exc X A))

noncomputable def moved (p : Set α) (d : α → ℝ) (μ : ℝ) (X : α) : ℝ := ⨅ Y : p, d Y + μ * dist Y.1 X

section
variable (z : ∀ X ∈ p, 0 ≤ d X) (m : 0 ≤ μ)
include z m

theorem moved_nonneg (X) : 0 ≤ moved p d μ X := Real.iInf_nonneg fun Y => add_nonneg (z _ Y.2) (by positivity)

theorem moved_le (y : Y ∈ p) (X) : moved p d μ X ≤ d Y + μ * dist Y X :=
  ciInf_le (f := fun Y : p => d Y + μ * dist Y.1 X) ⟨0, Set.forall_mem_range.2 fun Y => add_nonneg (z _ Y.2) (by positivity)⟩ ⟨Y, y⟩

theorem isConvex_moved (h : IsSublattice p) (n : p.Nonempty) (k : ∀ X ∈ p, ∀ Y ∈ p, d (X ⊔ Y) + d (X ⊓ Y) ≤ d X + d Y) (q : Set α) :
    IsConvex q μ (moved p d μ) := by
  have := n.to_subtype
  refine ⟨m, fun {X Y} _ _ => le_ciInf_add_ciInf fun U V => ?_, fun {X Y} _ _ => sub_le_iff_le_add.1 (le_ciInf fun U => ?_)⟩
  · have e : dist (U.1 ⊔ V) (X ⊔ Y) + dist (U.1 ⊓ V) (X ⊓ Y) ≤ dist U.1 X + dist V.1 Y := by
      simp only [dist_eq_excess_add_excess]; linarith [Hulls.excess_submodular₄ U.1 X V Y, Hulls.excess_submodular₄ X U Y V]
    linear_combination moved_le z m (h.1 U.2 V.2) (X ⊔ Y) + moved_le z m (h.2 U.2 V.2) (X ⊓ Y) + k _ U.2 _ V.2 + μ * e
  · linarith [moved_le z m U.2 X, mul_le_mul_of_nonneg_left (dist_triangle_right U.1 X Y) m]

end

theorem IsStep.mono (h : IsStep p A t S) (h' : IsStep p A t' S') (k : IsSublattice p) (lt : t < t') : S ≤ S' := by
  have := Hulls.excess_submodular₄ S A S' A
  rw [sup_idem, inf_idem] at this
  refine excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (le_of_mul_le_mul_left ?_ (sub_pos.2 lt)))
  linear_combination h.le (k.2 h.1 h'.1) + h'.le (k.1 h.1 h'.1) + this + t' * exc.eq_def S S' - t * excess_eq_rank_sub_rank_inf₂ S S'

theorem Samples.exists_chain (h : Samples p A l a) (k : IsSublattice p) (bot : ⊥ ∈ p) (top : IsGreatest p N) (c : IsConvex p μ g)
    (f : ∃ᶠ y in l, g (a y) ≤ s) {z : ℝ} (z1 : 1 ≤ z) (J : Finset (ℝ × α)) (n : ℕ) : ∃ c : ℕ → α, Monotone c ∧ (∀ j, c j ∈ p) ∧ c 0 = ⊥ ∧ c (n + 1) = N ∧
      ∑ j ∈ range n, g (c (j + 1)) ≤ n * s ∧ ∀ q ∈ J, 0 ≤ q.1 → IsStep p A q.1 q.2 →
        ∑ j ∈ range (n + 1), z ^ j * exc q.2 (c j) ≤ (n + 1) * (rk N + 1) * (1 + (z - 1) * q.1) ^ n := by
  have z0 : 0 ≤ z - 1 := by linarith
  have z0' : 0 ≤ z := by linarith
  induction n with
  | zero =>
    exact ⟨fun j => if j = 0 then ⊥ else N, monotone_nat_of_le_succ fun j => by cases j <;> simp, fun j => by cases j <;> simp [bot, top.1], rfl, rfl,
      by simp, fun q _ _ m => by simpa using (rk_mono (top.2 m.1)).trans (by simp)⟩
  | succ n ih =>
    obtain ⟨C, mono, mem, e0, eN, sum, pot⟩ := ih
    let b (S B : α) (j : ℕ) := exc S B - exc (S ⊓ C j) B
    have ev : ∀ᶠ y in l, ∀ q ∈ J, q.2 ∈ p → (z - 1) * ∑ j ∈ range (n + 1), z ^ j * b q.2 (a y) j ≤ (z - 1) * ∑ j ∈ range (n + 1), z ^ j * b q.2 A j + 1 :=
      J.eventually_all.2 fun q _ => eventually_imp_distrib_left.2 fun m => ((tendsto_finsetSum _ fun j _ =>
        ((h.tendsto m).sub (h.tendsto (k.2 m (mem j)))).const_mul _).const_mul _).eventually_le_const (lt_add_one _)
    obtain ⟨y, gy, ⟨my, -⟩, ev⟩ := (f.and_eventually (h.mem.and ev)).exists
    obtain ⟨D, d0, ds⟩ : ∃ D : ℕ → α, D 0 = ⊥ ∧ ∀ j, D (j + 1) = C j ⊔ C (j + 1) ⊓ a y := 
      ⟨fun j => j.casesOn ⊥ fun j => C j ⊔ C (j + 1) ⊓ a y, rfl, fun _ => rfl⟩
    refine ⟨D, monotone_nat_of_le_succ fun j => ?_, fun j => j.casesOn (d0 ▸ bot) fun j => ds j ▸ k.1 (mem j) (k.2 (mem _) my), d0, ?_, ?_, fun q m t0 st => ?_⟩
    · cases j
      · simp [d0]
      · rw [ds, ds]; exact sup_le_sup (mono (by simp)) (inf_le_inf_right _ (mono (by simp)))
    · rw [ds, eN, sup_eq_left]; exact inf_le_right.trans (top.2 my)
    · have := sum_le_sum (s := range (n + 1)) (f := fun j => g (D (j + 1))) (g := fun j => g (C j) + (g (C (j + 1) ⊓ a y) - g (C j ⊓ a y))) fun j _ => by
        have := c.sup_inf (mem j) (k.2 (mem (j + 1)) my)
        rw [← inf_assoc, inf_eq_left.2 (mono j.le_succ)] at this
        rw [ds]; linarith
      rw [sum_add_distrib, sum_range_sub (fun j => g (C j ⊓ a y)), sum_range_succ' fun j => g (C j), e0, eN, bot_inf_eq, inf_eq_right.2 (top.2 my)] at this
      push_cast; linarith
    have le := top.2 st.1
    have step := sum_le_sum (s := range (n + 1)) (f := fun j => z ^ (j + 1) * exc q.2 (D (j + 1))) (g := fun j => z ^ (j + 1) * exc q.2 (C (j + 1)) +
        (z - 1) * (z ^ j * b q.2 (a y) j) + (z ^ j * b q.2 (a y) j - z ^ (j + 1) * b q.2 (a y) (j + 1))) fun j _ => by
      have m := mono j.le_succ
      have r := rk_sup_add_inf (q.2 ⊓ C j) (q.2 ⊓ C (j + 1) ⊓ a y)
      rw [← inf_assoc, inf_eq_left.2 (inf_le_inf_left _ m)] at r
      have u : rk (q.2 ⊓ C j ⊔ q.2 ⊓ C (j + 1) ⊓ a y) ≤ rk (q.2 ⊓ D (j + 1)) := rk_mono (by rw [ds, inf_assoc]; exact le_inf_sup)
      simp only [b, excess_eq_rank_sub_rank_inf₂]
      linear_combination z ^ (j + 1) * (u - r)
    have old := (sum_range_succ' (fun j => z ^ j * exc q.2 (C j)) (n + 1)).symm.trans (sum_range_succ ..)
    rw [sum_add_distrib, sum_add_distrib, sum_range_sub' fun j => z ^ j * b q.2 (a y) j, ← mul_sum] at step
    have gen : ∑ j ∈ range (n + 1), z ^ j * b q.2 A j ≤ q.1 * ∑ j ∈ range (n + 1), z ^ j * exc q.2 (C j) := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => by linear_combination z ^ j * (st.le (k.2 st.1 (mem j)) - q.1 * excess_eq_rank_sub_rank_inf₂ q.2 (C j))
    have b0 : b q.2 (a y) 0 ≤ rk N := (sub_le_self _ (exc_nonneg ..)).trans ((excess_le_rk₂ ..).trans (rk_mono le))
    have bn : b q.2 (a y) (n + 1) = 0 := by simp [b, eN, inf_eq_left.2 le]
    have one : 1 ≤ (1 + (z - 1) * q.1) ^ (n + 1) := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    have r0 := rk_nonneg N
    rw [eN, excess_eq_zero₂.2 le, e0] at old
    rw [sum_range_succ', d0]
    push_cast
    linear_combination step + old + ev q m st.1 + (z - 1) * gen + b0 - z ^ (n + 1) * bn + (1 + (z - 1) * q.1) * pot q m t0 st + (rk N + 1) * one

variable {S : ℝ → α}

theorem Samples.sum_le (h : Samples p A l a) (k : IsSublattice p) (bot : ⊥ ∈ p) (top : IsGreatest p N) (c : IsConvex p μ g)
    (f : ∃ᶠ y in l, g (a y) ≤ s) (st : ∀ t ∈ Set.Icc 0 1, IsStep p A t (S t)) {m : ℕ} (m0 : 0 < m) :
    ∑ i ∈ range m, g (S ((i + 1) / m)) ≤ m * s + μ * (10 * rk N + 2) := by
  classical
  have μ0 := c.nonneg
  have r0 := rk_nonneg N
  have m1 : (1 : ℝ) ≤ m := mod_cast m0
  have st' {i} (l : i ∈ range m) := st ((i + 1) / m) ⟨by positivity, div_le_one_of_le₀ (mod_cast mem_range.1 l) m.cast_nonneg⟩
  let G (X) := g X + μ * rk X
  have lip {X Y} (x : X ∈ p) (y : Y ∈ p) : G X ≤ G Y + 2 * μ * exc X Y := by linear_combination c.le_add x y + μ * dist_eq_two_mul_excess X Y
  have cG : IsConvex p (2 * μ) G := ⟨by positivity, fun {X Y} x y => by linear_combination c.sup_inf x y + μ * rk_sup_add_inf X Y,
    fun {X Y} x y => by linear_combination lip x y + 2 * μ * excess_le_dist₂ X Y⟩
  have z1 : 1 < 1 + (m : ℝ)⁻¹ := by simpa
  obtain ⟨K, K0, small⟩ : ∃ K > 0, ((m * K : ℕ) + 1) * (rk N + 1) * (1 + (m : ℝ)⁻¹)⁻¹ ^ K ≤ (m : ℝ)⁻¹ := by
    have t := (((tendsto_self_mul_const_pow_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ z1)).const_mul (m : ℝ)).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ z1))).mul_const (rk N + 1)
    exact ((eventually_gt_atTop 0).and (t.eventually_le_const (u := (m : ℝ)⁻¹) (by simpa))).exists.imp fun K h => ⟨h.1, by push_cast; linarith [h.2]⟩
  obtain ⟨C, mono, mem, -, eN, sum, pot⟩ := h.exists_chain (s := s + μ * rk A) k bot top cG
    ((f.and_eventually h.mem).mono fun y h => by simp only [G, h.2.2]; linarith) z1.le ((range m).image fun i : ℕ => ((i + 1) / m, S ((i + 1) / m))) (m * K)
  have near {i} (l : i ∈ range m) : exc (S ((i + 1) / m)) (C ((5 + i) * K)) ≤ (m : ℝ)⁻¹ := by
    obtain big | lt := le_or_gt (m * K + 1) ((5 + i) * K)
    · rw [excess_eq_zero₂.2 ((top.2 (st' l).1).trans (eN ▸ mono big))]; positivity
    have := (single_le_sum (fun j _ => mul_nonneg (by positivity) (exc_nonneg ..)) (mem_range.2 lt)).trans
      (pot _ (mem_image_of_mem _ l) (by positivity) (st' l))
    have key : (1 + (1 + (m : ℝ)⁻¹ - 1) * ((i + 1) / m)) ^ m ≤ (1 + (m : ℝ)⁻¹) ^ (4 + i) := by
      have im : (i : ℝ) + 1 ≤ m := mod_cast mem_range.1 l
      rw [add_sub_cancel_left, ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) m.cast_nonneg).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (by positivity)) (Nat.cast_nonneg _)))
      push_cast; field_simp; nlinarith
    refine le_of_mul_le_mul_left (this.trans (le_trans ?_ (mul_le_mul_of_nonneg_left small (by positivity)))) (by positivity)
    rw [pow_mul, mul_left_comm, pow_mul, ← mul_pow, show 5 + i = 4 + i + 1 by omega, pow_succ, mul_inv_cancel_right₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by rw [add_sub_cancel_left]; positivity) key K) (by positivity)
  have blocks (n : ℕ) : K * ∑ i ∈ range n, G (C (i * K)) ≤ ∑ j ∈ range (n * K), G (C (j + 1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, add_one_mul, sum_range_add]
      refine add_le_add ih (le_trans (by simp) (card_nsmul_le_sum _ _ (G (C (n * K))) fun j _ => ?_))
      simpa [excess_eq_zero₂.2 (mono (show n * K ≤ n * K + j + 1 by omega))] using lip (mem (n * K)) (mem (n * K + j + 1))
  have h₁ : ∑ i ∈ range m, G (C (i * K)) ≤ m * (s + μ * rk A) :=
    le_of_mul_le_mul_left (((blocks m).trans sum).trans (by push_cast; linarith)) (Nat.cast_pos.2 K0)
  have h₂ := sum_le_sum fun i l => (lip (st' l).1 (mem _)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (near l) (by positivity)))
  have h₃ := sum_range_add (fun i => G (C (i * K))) 5 m
  rw [add_comm 5 m, sum_range_add] at h₃
  have h₄ := sum_le_sum (s := range 5) fun i _ => (lip (mem ((m + i) * K)) (mem (i * K))).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((excess_le_rk₂ ..).trans (rk_mono (top.2 (mem _)))) (by positivity)))
  let ψ (i : ℕ) := exc (S (i / m)) A - i / m * rk (S (i / m))
  have h₅ := sum_le_sum (s := range m) (f := fun i => m * (ψ i - ψ (i + 1))) (g := fun i => rk (S ((i + 1) / m))) fun i l => by
    have := (st (i / m) ⟨by positivity, div_le_one_of_le₀ (mod_cast (mem_range.1 l).le) m.cast_nonneg⟩).le (st' l).1
    rw [← le_div_iff₀' (by positivity)]; simp only [ψ]; push_cast; linear_combination this
  have h₆ : rk A ≤ ψ 0 - ψ m := by
    obtain ⟨y, my, e⟩ := (f.and_eventually h.mem).exists.imp fun _ => And.right
    have : l.NeBot := (frequently_true_iff_neBot l).1 (f.mono fun _ _ => trivial)
    have := le_of_tendsto (h.tendsto top.1) (h.mem.mono fun y h => (h.2 ▸ excess_of_ge₂ (top.2 h.1)).le)
    simp only [ψ, Nat.cast_zero, zero_div, div_self (one_pos.trans_le m1).ne']
    linarith [(st 1 (by simp)).le top.1, exc_nonneg (S 0) A]
  rw [← mul_sum, sum_range_sub'] at h₅
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h₂ h₄
  have e : ∑ i ∈ range m, G (S ((i + 1) / m)) = ∑ i ∈ range m, g (S ((i + 1) / m)) + μ * ∑ i ∈ range m, rk (S ((i + 1) / m)) := by
    rw [mul_sum, ← sum_add_distrib]
  push_cast at h₄
  linear_combination h₁ + h₂ - h₃ + h₄ + μ * h₅ + μ * m * h₆ - e + 2 * μ * mul_inv_cancel₀ (one_pos.trans_le m1).ne'

theorem Samples.jensen (h : Samples p A l a) (k : IsSublattice p) (bot : ⊥ ∈ p) (top : IsGreatest p N) (c : IsConvex p μ g)
    (f : ∀ s' > s, ∃ᶠ y in l, g (a y) ≤ s') (st : ∀ t ∈ Set.Ioc 0 1, IsStep p A t (S t)) :
    IntervalIntegrable (fun t => g (S t)) volume 0 1 ∧ ∫ t in 0..1, g (S t) ≤ s := by
  wlog st' : ∀ t ∈ Set.Icc 0 1, IsStep p A t (S t) generalizing S
  · have e : Set.EqOn (fun t => g (Function.update S 0 ⊥ t)) (fun t => g (S t)) (.uIoc 0 1) := fun t m => by
      rw [Set.uIoc_of_le zero_le_one] at m; simp [m.1.ne']
    have k (t) (m : t ∈ Set.Icc (0 : ℝ) 1) : IsStep p A t (Function.update S 0 ⊥ t) := by
      obtain rfl | z := m.1.eq_or_lt
      · exact ⟨by simpa, by simp [excess_eq_zero₂.2 (bot_le (a := A))]⟩
      · simpa [z.ne'] using st t ⟨z, m.2⟩
    have := this (fun t m => k t ⟨m.1.le, m.2⟩) k
    exact ⟨this.1.congr e, (intervalIntegral.integral_congr_ae (.of_forall e)).ge.trans this.2⟩
  have μ0 := c.nonneg
  have mono : MonotoneOn S (.Icc 0 1) := monotoneOn_iff_forall_lt.2 fun t m t' m' => (st' t m).mono (st' t' m') k
  have lip {t t'} (m m') (l : t ≤ t') := dist_of_le (mono m m' l) ▸ c.le_add (st' t m).1 (st' t' m').1
  have int : IntervalIntegrable (fun t => g (S t)) volume 0 1 := by
    have a : MonotoneOn (fun t => g (S t) + μ * rk (S t)) (.Icc 0 1) := fun t m t' m' l => by linarith [lip m m' l]
    have b : MonotoneOn (fun t => μ * rk (S t)) (.Icc 0 1) := fun t m t' m' l => mul_le_mul_of_nonneg_left (rk_mono (mono m m' l)) μ0
    rw [← Set.uIcc_of_le zero_le_one] at a b
    simpa using a.intervalIntegrable.sub b.intervalIntegrable
  refine ⟨int, le_of_forall_gt_imp_ge_of_dense fun s' lt => ?_⟩
  refine ge_of_tendsto (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (μ * (11 * rk N + 2))).const_add s') ((eventually_gt_atTop 0).mono fun m m0 => ?_)
  have z : (0 : ℝ) < m := mod_cast m0
  have mem {i : ℕ} (l : i ≤ m) : (i / m : ℝ) ∈ Set.Icc 0 1 := ⟨by positivity, div_le_one_of_le₀ (mod_cast l) z.le⟩
  have part (i : ℕ) (l : i < m) : IntervalIntegrable (fun t => g (S t)) volume (i / m) ((i + 1 : ℕ) / m) :=
    int.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc (mem l.le)) (Set.Icc_subset_uIcc (mem l)))
  have := sum_le_sum fun i (l : i ∈ range m) => intervalIntegral.integral_mono_on (by gcongr; simp) (part i (mem_range.1 l))
    (intervalIntegrable_const (c := g (S ((i + 1 : ℕ) / m)) + μ * (rk (S ((i + 1 : ℕ) / m)) - rk (S (i / m))))) fun t k => by
      have l := mem_range.1 l
      have mt := Set.Icc_subset_Icc (mem l.le).1 (mem l).2 k
      linear_combination lip mt (mem l) k.2 + μ * rk_mono (mono (mem l.le) mt k.1)
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun i => i / m) part, Nat.cast_zero, zero_div, div_self z.ne'] at this
  simp only [intervalIntegral.integral_const, show ∀ i : ℕ, ((i + 1 : ℕ) / m - i / m : ℝ) = (m : ℝ)⁻¹ by intro; push_cast; ring, smul_eq_mul, ← mul_sum,
    sum_add_distrib, sum_range_sub fun i : ℕ => rk (S (i / m))] at this
  refine this.trans ((inv_mul_le_iff₀ z).2 ?_)
  rw [mul_add (m : ℝ), mul_div_cancel₀ _ z.ne']; push_cast
  linear_combination h.sum_le k bot top c (f s' lt) st' m0 + μ * rk_mono (top.2 (st' _ (mem le_rfl)).1) + μ * rk_nonneg (S (0 / m))

theorem exists_mul_le_integral {f : ℝ → ℝ} {a b : ℝ} (i : IntervalIntegrable f volume a b) (l : a < b) : ∃ t ∈ Set.Ioo a b, (b - a) * f t ≤ ∫ t in a..b, f t := by
  by_contra! h
  have := intervalIntegral.intervalIntegral_pos_of_pos_on ((i.const_mul (b - a)).sub intervalIntegrable_const) (fun t m => sub_pos.2 (h t m)) l
  simp [intervalIntegral.integral_sub (i.const_mul (b - a)) intervalIntegrable_const] at this

end Grand.Base
