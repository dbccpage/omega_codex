import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.Basic
import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Scaling.TensorLattice
import Gln.GaussianModel.FiniteCovers.Algebraicity.Flags.Main
import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Average.FlagsTransports
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.Sec
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags NeutralBundleDegrees Filter Topology MeasureTheory

theorem le_of_second_order {g n : ℝ → ℝ} {a b : ℝ} (le : a ≤ b)
    (h : ∀ s t, a ≤ s → s ≤ t → t ≤ b → g s - g t ≤ (t - s) * (n s - n t)) : g a ≤ g b := by
  have (k : ℕ) : ∀ s t, a ≤ s → s ≤ t → t ≤ b → g s - g t ≤ (t - s) * (n s - n t) * (1 / 2) ^ k := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      intro s t x y z
      rw [pow_succ]
      linarith [ih s ((s + t) / 2) x (by linarith) (by linarith), ih ((s + t) / 2) t (by linarith) (by linarith) z]
  have := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) one_half_lt_one).const_mul _)
    fun k => this k a b le_rfl le le_rfl
  linarith

variable {L M N : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] [CompleteLattice N] [GaussianFoundations.RankLattice N] [CompleteSpace N] {x y : GaussianFoundations.Flag L} {s t : ℝ}

@[simp] theorem len_whole : GaussianFoundations.rk (⊤ : L) = GaussianFoundations.rk (⊤ : L) := rfl

theorem _root_.Filter.Tendsto.toLen {ι : Type*} {l : Filter ι} {f : ι → L} {X : L} (h : Tendsto f l (𝓝 X)) :
    Tendsto (fun i => GaussianFoundations.rk (f i)) l (𝓝 (GaussianFoundations.rk X)) := (GaussianFoundations.continuous_rk.tendsto X).comp h

def surplus (y : GaussianFoundations.Flag L) (t : ℝ) : ℝ := GaussianFoundations.Flag.excess y 0 t

theorem surplus_eq (y : GaussianFoundations.Flag L) (t : ℝ) : surplus y t = GaussianFoundations.Flag.excess y (GaussianFoundations.Flag.const t) 0 := by rw [surplus, FiniteCoverTheory.Flags.excess_eq_shift, shift_origin]

theorem surplus_sub (y : GaussianFoundations.Flag L) (h : s ≤ t) :
    surplus y s - surplus y t ∈ Set.Icc ((t - s) * GaussianFoundations.rk (y t)) ((t - s) * GaussianFoundations.rk (y s)) := by
  have i := (integrable_gap y (GaussianFoundations.Flag.const s)).sub (integrable_gap y (GaussianFoundations.Flag.const t))
  have j (a : ℝ) : Integrable ((Set.Ioc s t).indicator fun _ => a) := (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  have e (a : ℝ) : (t - s) * a = ∫ u, (Set.Ioc s t).indicator (fun _ => a) u := by simp [h]
  rw [surplus_eq, surplus_eq, gap_eq_integral, gap_eq_integral, ← integral_sub' (integrable_gap ..) (integrable_gap ..), e, e]
  refine ⟨integral_mono (j _) i fun u => ?_, integral_mono i (j _) fun u => ?_⟩ <;>
  · simp only [Set.indicator_apply, Set.mem_Ioc, Pi.sub_apply, GaussianFoundations.Flag.const_apply, ← not_le]
    by_cases a : u ≤ s
    · simp [a, a.trans h]
    by_cases b : u ≤ t
    · simp [a, b, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, gap_eq, len_le_len (GaussianFoundations.Flag.antitone y b), len_le_len (GaussianFoundations.Flag.antitone y (le_of_not_ge a))]
    · simp [a, b]

theorem surplus_of_le (h : y ≤ GaussianFoundations.Flag.const t) : surplus y t = 0 := (surplus_eq ..).trans (gap_of_le h)

theorem surplus_of_ge (one : GaussianFoundations.rk (⊤ : L) = 1) (h : GaussianFoundations.Flag.const t ≤ y) : surplus y t = GaussianFoundations.Flag.mean y - t := by
  rw [surplus_eq, gap_of_ge h, GaussianFoundations.Flag.mean_const, one, one_mul]

theorem size_sq_eq (h : 0 ≤ y) : ‖y‖ ^ 2 = 2 * ∫ t in Set.Ioi 0, surplus y t := by
  rw [← dist_origin_left, FiniteCoverTheory.Flags.dist_sq_eq_calls]
  refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun t m => ?_)
  exact add_eq_left.2 ((excess_eq_shift y 0 t).trans (gap_of_le (h.trans (GaussianFoundations.Flag.le_shift _ (le_of_lt m)))))

theorem sum_len_step_le (one : GaussianFoundations.rk (⊤ : L) = 1) (h : 0 ≤ y) {α δ : ℝ} (a : 0 ≤ α) (d : 0 ≤ δ) (n : ℕ) :
    ∑ i ∈ .range n, α * GaussianFoundations.rk (y (i * α - δ)) ≤ GaussianFoundations.Flag.mean y + δ + α := by
  refine (Finset.sum_le_sum (g := fun i : ℕ => surplus y ((i - 1) * α - δ) - surplus y (((i + 1 : ℕ) - 1) * α - δ))
    fun i _ => ?_).trans ?_
  · have := (surplus_sub y (s := (i - 1) * α - δ) (t := i * α - δ) (by linarith)).1
    simp only [Nat.cast_succ, add_sub_cancel_right]
    linarith
  · rw [Finset.sum_range_sub' fun i : ℕ => surplus y ((i - 1) * α - δ),
      surplus_of_ge one ((anchor_nonpos (by simp; linarith)).trans h), Nat.cast_zero]
    linarith [show 0 ≤ surplus y ((n - 1) * α - δ) from GaussianFoundations.Flag.excess_nonneg ..]

theorem d1_eq_two_mul (h : ∀ t, GaussianFoundations.rk (x t) = GaussianFoundations.rk (y t)) : dist₁ x y = 2 * GaussianFoundations.Flag.excess x y 0 := by
  simp only [GaussianFoundations.dist_eq_excess_add_excess, d1_eq, two_mul, gap_eq_integral]
  simp only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, gap_eq, h, inf_comm]

theorem corank_le {f : GaussianFoundations.Flag.Map L N} {g : GaussianFoundations.Flag.Map M N} (h : Shtuka₂.Indep f g) {y : GaussianFoundations.Flag M} {n : ℝ} (cap : y ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0))
    (k : ∀ a, 0 ≤ a → a ≤ 1 → 1 - n * a ≤ GaussianFoundations.rk (x a)) (pos : 0 ≤ n) :
    GaussianFoundations.exc ⊤ ((GaussianFoundations.Flag.map x f + GaussianFoundations.Flag.map y g) 0) ≤ n * -GaussianFoundations.Flag.mean y := by
  set P := (GaussianFoundations.Flag.map x f + GaussianFoundations.Flag.map y g) 0
  have one : GaussianFoundations.rk (⊤ : M) = 1 := by simpa [h.total_eq] using h.right.rk_top.symm
  have sub (t) : f (x t) ⊓ g (y (-t)) ≤ P := by
    simpa using inf_apply_le_add_apply (GaussianFoundations.Flag.map x f) (GaussianFoundations.Flag.map y g) t (-t)
  have := le_of_second_order (a := 0) (b := 1) (n := fun t => -n * GaussianFoundations.rk (y (-t)))
    (g := fun t => n * (t * GaussianFoundations.rk (y (-t)) - surplus y (-t)) - GaussianFoundations.exc (g (y (-t))) P) zero_le_one fun s t s0 le t1 => by
      have m := GaussianFoundations.Flag.antitone y (neg_le_neg le)
      have a := FiniteCoverTheory.Flags.excess_mono_left (z := g (y (-s))) (le_inf (sub t) inf_le_right)
      simp only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (g.mono m), h.len_inf, inf_comm _ P, h.right.rk_eq] at a ⊢
      nlinarith [mul_le_mul_of_nonneg_right (k t (s0.trans le) t1) (sub_nonneg.2 (len_le_len m)),
        mul_le_mul_of_nonneg_left (surplus_sub y (neg_le_neg le)).2 pos]
  have z := len_le_len (le_inf inf_le_right (sub 0))
  rw [h.len_inf] at z
  rw [step_eq_top cap le_rfl, g.top, surplus_of_ge one cap.1, surplus_of_le (by simpa using cap.2), len_whole, one,
    GaussianFoundations.excess_eq_rank_sub_rank_inf₂ (g _), h.right.rk_eq] at this
  nlinarith [mul_le_mul_of_nonneg_right (k 0 le_rfl zero_le_one) (GaussianFoundations.rk_nonneg (y (-0)))]

open Shtuka₂.Scaling in
theorem gap_le_of_cond {ι : Type} {s : Finset ι} {φ : BoundedLatticeHom M L} {T lo y : L} {k : ι → L} (Z : ι → M)
    (slot : ∀ i ∈ s, Slot φ T (k i)) (onto : GaussianFoundations.exc T (s.inf k) = ∑ i ∈ s, GaussianFoundations.exc T (k i)) (le : lo ≤ T) (low : ∀ i ∈ s, lo ≤ k i)
    (h : y ≤ T) : GaussianFoundations.exc y lo ≤ GaussianFoundations.exc T lo + ∑ i ∈ s, (GaussianFoundations.exc y (cond φ T (k i) (Z i)) - GaussianFoundations.exc T (k i) * (1 - GaussianFoundations.rk (Z i))) := by
  have a := gap_eq_sum (c := fun i => cond φ T (k i) (Z i)) (fun _ _ => le_cond) (fun i m => (slot i m).cond_le _) onto
  have b := gap_le_sum s y fun i => cond φ T (k i) (Z i)
  have l : lo ≤ s.inf fun i => cond φ T (k i) (Z i) := Finset.le_inf fun i m => (low i m).trans le_cond
  generalize (s.inf fun i => cond φ T (k i) (Z i)) = X at a b l
  have t := GaussianFoundations.excess_triangle₄ y (T ⊓ X) lo
  rw [GaussianFoundations.excess_of_ge₂ (le_inf le l), GaussianFoundations.excess_eq_rank_sub_rank_inf₂ y (T ⊓ X), ← inf_assoc, inf_eq_left.2 h, ← GaussianFoundations.excess_eq_rank_sub_rank_inf₂] at t
  rw [Finset.sum_congr rfl fun i m => (slot i m).gap_top (Z i), GaussianFoundations.excess_eq_rank_sub_rank_inf₂] at a
  rw [Finset.sum_sub_distrib, GaussianFoundations.excess_of_ge₂ le]
  linarith

theorem sSup_mem_of_isClosed {D E : Set L} (bot : ⊥ ∈ D) (sup : SupClosed D) (le : D ⊆ E) (closed : IsClosed E) : sSup D ∈ E := by
  rw [(sSup_le fun X m => GaussianFoundations.Flag.le_lub (fun X : D => X.1) ⟨X, m⟩).antisymm (GaussianFoundations.Flag.lub_le fun X => le_sSup X.2)]
  exact closed.mem_of_tendsto (GaussianFoundations.Flag.tendsto_lub _)
    (.of_forall fun s => le (Finset.sup_mem D bot (fun _ a _ b => sup a b) _ _ fun X _ => X.2))

theorem finset_inf_mem {ι : Type} {s : Finset ι} {f : ι → L} {D : CompleteSublattice L} (h : ∀ i ∈ s, f i ∈ D) : s.inf f ∈ D :=
  Finset.inf_mem (D : Set L) D.top_mem (fun _ a _ b => D.infClosed a b) _ _ h

theorem indic_mono {X Y : L} (h : X ≤ Y) : GaussianFoundations.Flag.ind X ≤ GaussianFoundations.Flag.ind Y := ind_mono h

theorem inf_mem {D : CompleteSublattice L} {X Y : L} (h : X ∈ D) (k : Y ∈ D) : X ⊓ Y ∈ D := D.infClosed h k

theorem gap_le_dist (one : GaussianFoundations.rk (⊤ : L) = 1) (x y : GaussianFoundations.Flag L) : GaussianFoundations.Flag.excess x y 0 ≤ dist x y :=
  (gap_le_d1 ..).trans (le_of_sq_le_sq ((FiniteCoverTheory.Flags.d1_sq_le x y).trans_eq (by rw [one, one_mul])) dist_nonneg)

theorem exists_span (X : ℝ → ℝ → L) (h : ∀ a a', 0 ≤ a → 0 ≤ a' → 1 < a + a' → X a a' = ⊥) : ∃ U : GaussianFoundations.Flag L, (U ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const 1)) ∧
    (∀ a a', 0 ≤ a → 0 ≤ a' → X a a' ≤ U (a + a')) ∧
    (∀ {s t Y}, 0 < s → s < t → (∀ a a', s ≤ a + a' → X a a' ≤ Y) → U t ≤ Y) ∧
    ∀ D : CompleteSublattice L, (∀ a a', X a a' ∈ D) → ∀ t, U t ∈ D := by
  let g (t : ℝ) : L := if t ≤ 0 then ⊤ else sSup {Y | ∃ a a', 0 ≤ a ∧ 0 ≤ a' ∧ t ≤ a + a' ∧ X a a' = Y}
  have k : FiniteCoverTheory.Flags.Steps 0 1 g := by
    refine ⟨fun s t le => ?_, fun t lt => ite_eq_left lt.le, fun t lt => (ite_eq_right (by linarith)).trans (sSup_eq_bot.2 ?_)⟩
    · simp only [g]
      split_ifs
      exacts [le_top, by linarith, le_top, sSup_le_sSup fun Y ⟨a, a', x, y, z, e⟩ => ⟨a, a', x, y, le.trans z, e⟩]
    · exact fun Y ⟨a, a', x, y, z, e⟩ => e ▸ h a a' x y (lt.trans_le z)
  refine ⟨_, k.inCap, fun a a' x y => le_trans ?_ (k.le_step _), fun {s t Y} pos lt le => (k.step_le lt).trans ?_, fun D m t => ?_⟩
  · simp only [g]
    split_ifs
    exacts [le_top, le_sSup ⟨a, a', x, y, le_rfl, rfl⟩]
  · exact (ite_eq_right pos.not_ge).trans_le (sSup_le fun Y ⟨a, a', _, _, z, e⟩ => e ▸ le a a' z)
  · rw [(k.step_eq t).trans (sInf_image (s := {s | s < t}) (f := g)).symm]
    refine D.sInfClosed (Set.image_subset_iff.2 fun s _ => ?_)
    simp only [g, Set.mem_preimage]
    split_ifs
    exacts [D.top_mem, D.sSupClosed fun Y ⟨a, a', _, _, _, e⟩ => e ▸ m a a']

theorem tendsto_step (y : GaussianFoundations.Flag L) (t : ℝ) : Tendsto (⇑y) (𝓝[<] t) (𝓝 (y t)) :=
  (GaussianFoundations.Flag.tendsto_left y t).mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self)

end FiniteCoverTheory.DivisibilityMarkings.Av.Sec
