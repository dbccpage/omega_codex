import Gln.GaussianModel.FiniteCovers.Algebraicity.Systems.StableDistance
import Gln.GaussianModel.FiniteCovers.Algebraicity.Averages.Defs
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Completion
open Shtuka₂ FiniteCoverTheory.Flags Filter Topology Lens LiftableMetricFamily
variable {S : System} {Ω Γ A B A' B' : Type}

section
variable {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L]

theorem dist_sq_eq (y z : GaussianFoundations.Flag L) : dist y z ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 - 2 * GaussianFoundations.Flag.pair y z := by rw [pair_eq]; ring

theorem eq_of_pair {y z : GaussianFoundations.Flag L} (a : ‖y‖ ^ 2 ≤ GaussianFoundations.Flag.pair y z) (b : ‖z‖ ^ 2 ≤ GaussianFoundations.Flag.pair y z) : y = z :=
  dist_eq_zero.1 (by nlinarith [dist_sq_eq y z])

theorem cn (z x y : GaussianFoundations.Flag L) (t : unitInterval) :
    dist z (chord x y t) ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - (1 - t) * t * dist x y ^ 2 := by
  have p := sub_nonneg.2 t.2.2
  have : ‖chord x y t‖ ^ 2 = _ := GaussianFoundations.Flag.norm_add_sq ..
  rw [GaussianFoundations.Flag.norm_smul _ p, GaussianFoundations.Flag.norm_smul _ t.2.1, GaussianFoundations.Flag.pair_smul_left _ _ p, GaussianFoundations.Flag.pair_smul_right _ _ t.2.1] at this
  simp only [dist_sq_eq, GaussianFoundations.Flag.pair_comm z]
  linarith [pair_chord x y z t]

end

def IsSlice (y : S.Flag (Ω × B)) (s : S.Flag Ω) : Prop :=
  ∀ (A : Spare) (x : S.Flag (Ω × A)), (flags S).off x s ^ 2 + (flags S).off y s ^ 2 ≤ (flags S).far y x ^ 2

def slice (y : S.Flag (Ω × B)) : S.Flag Ω := Classical.epsilon (IsSlice y)

def mix (t : unitInterval) (x : S.Flag (Ω × A)) (y : S.Flag (Ω × B)) : S.Flag (Ω × A × B) :=
  chord (fst.right.flag x) (snd.right.flag y) t

def Power (B : Type) : ℕ → Type
  | 0 => B
  | n + 1 => Power B n × B

instance [Finite B] (n) : Finite (Power B n) := n.rec ‹_› fun n _ => inferInstanceAs (Finite (Power B n × B))

instance [Nonempty B] (n) : Nonempty (Power B n) := n.rec ‹_› fun n _ => inferInstanceAs (Nonempty (Power B n × B))

def mean (y : S.Flag (Ω × B)) : ∀ n, S.Flag (Ω × Power B n)
  | 0 => y
  | n + 1 => mix ⟨((n + 2 : ℕ) : ℝ)⁻¹, by positivity, Nat.cast_inv_le_one _⟩ (mean y n) y

variable [Finite Ω] [Nonempty Ω] [Finite Γ] [Nonempty Γ] [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite A']
  [Nonempty A'] [Finite B'] [Nonempty B']

theorem far_chord (y : S.Flag (Ω × B)) (x x' : S.Flag (Ω × A)) (t : unitInterval) : (flags S).far y (chord x x' t) ^ 2 ≤
    (1 - t) * (flags S).far y x ^ 2 + t * (flags S).far y x' ^ 2 - (1 - t) * t * dist x x' ^ 2 := by
  simp only [far, flag_chord, ← dist_flag (snd : Lens A (B × A)).right x x']
  exact cn ..

theorem exists_isSlice (complete : (flags S).Complete) (y : S.Flag (Ω × B)) : ∃ s, IsSlice y s := by
  let f (z : Σ A : Spare, S.Flag (Ω × A)) := (flags S).far y z.2
  have bdd : BddBelow (Set.range f) := ⟨0, Set.forall_mem_range.2 fun _ => dist_nonneg⟩
  obtain ⟨r, -, lim, mem⟩ := exists_seq_tendsto_sInf ⟨_, Set.mem_range_self ⟨⟨B⟩, y⟩⟩ bdd
  choose u e using mem
  obtain rfl := funext e
  set V := sInf (Set.range f)
  have le (z) : V ≤ f z := csInf_le bdd ⟨z, rfl⟩
  have sq (z) : V ^ 2 ≤ f z ^ 2 := pow_le_pow_left₀ (ge_of_tendsto' lim fun _ => dist_nonneg) (le z) 2
  let e (z) := √(2 * (f z ^ 2 - V ^ 2))
  have small : Tendsto (fun n => e (u n)) atTop (𝓝 0) := by
    simpa [e] using ((tendsto_sub_nhds_zero_iff.2 (lim.pow 2)).const_mul 2).sqrt
  obtain ⟨s, h⟩ := Complete.exists_off_le complete (fun z : Σ A : Spare, S.Flag (Ω × A) => z.2) e (fun z z' => by
    have a := (sq ⟨⟨z.1 × z'.1⟩, mix ⟨1 / 2, by norm_num⟩ z.2 z'.2⟩).trans (far_chord y _ _ _)
    have b (z) : e z ^ 2 = 2 * (f z ^ 2 - V ^ 2) := Real.sq_sqrt (by linarith [sq z])
    rw [show (flags S).far y (fst.right.flag z.2) = f z from (flags S).far_right ..,
      show (flags S).far y (snd.right.flag z'.2) = f z' from (flags S).far_right ..] at a
    refine le_of_sq_le_sq ?_ (by positivity)
    dsimp only [far] at a ⊢
    linarith [b z, b z', show 0 ≤ e z * e z' by positivity]) u small
  have best : (flags S).off y s ≤ V := ge_of_tendsto' (by simpa only [add_zero] using lim.add small) fun n =>
    ((flags S).off_le y (u n).2 s).trans (add_le_add le_rfl (h _))
  refine ⟨s, fun A x => le_of_tendsto (x := 𝓝[>] 0) (f := fun t : ℝ => (1 - t) * (flags S).off x s ^ 2 + (flags S).off y s ^ 2)
    ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t m
  have a := (pow_le_pow_left₀ (off_nonneg ..) (best.trans (le ⟨A, _⟩)) 2).trans (far_chord y (fst.flag s) x ⟨t, m.1.le, m.2⟩)
  rw [show (flags S).far y (fst.flag s) = _ from (flags S).far_fst .., show dist _ x = (flags S).off x s from dist_comm ..] at a
  exact le_of_mul_le_mul_left (by dsimp only at a; linarith) m.1

namespace IsSlice
variable {y : S.Flag (Ω × B)} {s : S.Flag Ω} (h : IsSlice y s)
include h

theorem pair_le (x : S.Flag Ω) : GaussianFoundations.Flag.pair (fst.flag x) y - GaussianFoundations.Flag.pair x s ≤ GaussianFoundations.Flag.pair (fst.flag s) y - ‖s‖ ^ 2 := by
  have a := h ⟨B⟩ ((flags S).lift fst x)
  rw [far_fst] at a
  simp only [off, dist_sq_eq, pair_flag, size_flag, GaussianFoundations.Flag.pair_comm y] at a
  linarith

theorem pair_self : GaussianFoundations.Flag.pair (fst.flag s) y = ‖s‖ ^ 2 := by
  have a := h.pair_le 0
  have b := h.pair_le ((2 : ℝ) • s)
  simp only [flag_zero, GaussianFoundations.Flag.pair_zero_left, flag_dil, GaussianFoundations.Flag.pair_smul_left _ _ zero_le_two, GaussianFoundations.Flag.pair_self] at a b
  linarith

theorem le_pair (x : S.Flag Ω) : GaussianFoundations.Flag.pair (fst.flag x) y ≤ GaussianFoundations.Flag.pair x s := by linarith [h.pair_le x, h.pair_self]

theorem len_eq : GaussianFoundations.Flag.mean s = GaussianFoundations.Flag.mean y := by
  have k (a : ℝ) := h.le_pair (GaussianFoundations.Flag.const a)
  simp only [flag_anchor, GaussianFoundations.Flag.pair_const_left] at k
  linarith [k 1, k (-1)]

theorem eq {x : S.Flag Ω} (a : ‖x‖ ^ 2 ≤ GaussianFoundations.Flag.pair (fst.flag x) y) (b : GaussianFoundations.Flag.pair (fst.flag s) y ≤ GaussianFoundations.Flag.pair s x) : s = x :=
  eq_of_pair (h.pair_self ▸ b) (GaussianFoundations.Flag.pair_comm x s ▸ a.trans (h.le_pair x))

theorem off_mix (t : unitInterval) (x : S.Flag (Ω × A)) :
    (flags S).off (mix t x y) s ^ 2 ≤ (1 - t) ^ 2 * (flags S).off x s ^ 2 + t ^ 2 * (flags S).off y s ^ 2 := by
  have a : (flags S).off (mix t x y) s ^ 2 ≤ (1 - t) * (flags S).off (A := A × B) ((flags S).lift fst.right x) s ^ 2 +
    t * (flags S).off (A := A × B) ((flags S).lift snd.right y) s ^ 2 - (1 - t) * t * (flags S).far x y ^ 2 := by
    simp only [off, dist_comm _ (fst.flag s)]; exact cn ..
  rw [off_right, off_right, far_comm] at a
  linarith [mul_le_mul_of_nonneg_left (h ⟨A⟩ x) (mul_nonneg (sub_nonneg.2 t.2.2) t.2.1)]

theorem tends : (flags S).Tends (mean y) s := by
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ((flags S).off y s ^ 2)).sqrt
  rw [zero_mul, Real.sqrt_zero] at lim
  refine .of_le lim (.of_forall fun n => Real.le_sqrt_of_sq_le ?_)
  induction n with
  | zero => simp only [Nat.cast_zero, zero_add, div_one, one_mul]; rfl
  | succ n ih =>
    refine (h.off_mix _ (mean y n)).trans ((add_le_add (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) le_rfl).trans_eq ?_)
    push_cast; field_simp; ring

end IsSlice

theorem box_right (a : Lens A A') (b : Lens B B') (x : S.Flag (Ω × A)) (y : S.Flag (Γ × B)) :
    box (a.right.flag x) (b.right.flag y) = (a.prod b).right.flag (box x y) := by
  simp only [box_eq, factor_flag_add, flag_flag]
  congr 2 <;> ext <;> simp

theorem box_fst (x : S.Flag Ω) (y : S.Flag Γ) : box (A := A) (B := B) (fst.flag x) (fst.flag y) = fst.flag (S.oplus x y) := by
  simp only [box_eq, oplus_eq, factor_flag_add, flag_flag]; rfl

theorem pair_right (a : Lens A A') (w : S.Flag Ω) (x : S.Flag (Ω × A)) : GaussianFoundations.Flag.pair (fst.flag w) (a.right.flag x) = GaussianFoundations.Flag.pair (fst.flag w) x := by
  rw [← pair_flag a.right _ x, flag_flag]
  congr 2; ext <;> simp

theorem le_pair_box (exact : S.Exact) (t : unitInterval) {x : S.Flag (Ω × A)} {y : S.Flag (Ω × B)} {x' : S.Flag (Γ × A')}
    {y' : S.Flag (Γ × B')} {w} (h : GaussianFoundations.Flag.pair (fst.flag w) (box y y') ≤ GaussianFoundations.Flag.pair (fst.flag w) (box x x')) :
    GaussianFoundations.Flag.pair (fst.flag w) (box y y') ≤ GaussianFoundations.Flag.pair (fst.flag w) (box (mix t x y) (mix t x' y')) := by
  have e : box (mix t x y) (mix t x' y') =
      chord (box (fst.right.flag x) (fst.right.flag x')) (box (snd.right.flag y) (snd.right.flag y')) t := by
    simp only [box, mix, chord_eq_smul_add_smul, ← S.oplus_add_oplus₂ _ _ _ _ exact, ← S.dil_oplus, S.move_add₂, S.move_dil]
  rw [e, GaussianFoundations.Flag.pair_comm _ (chord ..)]
  refine le_trans ?_ (pair_chord ..)
  simp only [GaussianFoundations.Flag.pair_comm _ (fst.flag w), box_right, pair_right]
  nlinarith [t.2.2]

theorem isSlice (complete : (flags S).Complete) (y : S.Flag (Ω × B)) : IsSlice y (slice y) :=
  Classical.epsilon_spec (exists_isSlice complete y)

theorem slice_box (complete : (flags S).Complete) (exact : S.Exact) (y : S.Flag (Ω × A)) (z : S.Flag (Γ × B)) :
    slice (box y z) = S.oplus (slice y) (slice z) := by
  have h := isSlice complete y
  have k := isSlice complete z
  refine (isSlice complete _).eq ?_ (ge_of_tendsto' ((Tends.const (M := flags S) _).pair (h.tends.box k.tends)) fun n => ?_)
  · rw [← box_fst, box, box, S.pair_move, S.pair_oplus _ _ _ _ exact, S.size_oplus_sq _ _ exact, h.pair_self, k.pair_self]
    simp only [len_flag, h.len_eq, k.len_eq]
    linarith
  induction n with
  | zero => rfl
  | succ n ih => exact le_pair_box exact _ ih

def slices (complete : (flags S).Complete) (exact : S.Exact) : Slices S where
  slice := slice
  le_pair x y := by rw [oplus_zero]; exact (isSlice complete y).le_pair x
  pair_self y := by rw [oplus_zero]; exact (isSlice complete y).pair_self
  slice_prod := slice_box complete exact
  slice_oplus x y := by
    have e (w) : GaussianFoundations.Flag.pair (fst.flag w) (S.oplus x y) = GaussianFoundations.Flag.pair w (GaussianFoundations.Flag.shift x (GaussianFoundations.Flag.mean y)) := by
      rw [← oplus_zero, S.pair_oplus _ _ _ _ exact, GaussianFoundations.Flag.pair_shift_right]; simp [mul_comm]
    exact (isSlice complete _).eq (by rw [e, GaussianFoundations.Flag.pair_self]) (e _).le
  slice_move {_ _ Γ _} _ _ _ _ e f y := by
    have := Finite.of_equiv _ e; have := e.symm.nonempty; have := Finite.of_equiv _ f; have := f.symm.nonempty
    have k (w) : GaussianFoundations.Flag.pair (fst.flag (S.move e w)) (S.move (e.prodCongr f) y) = GaussianFoundations.Flag.pair (fst.flag w) y := by
      rw [← S.pair_move (e.prodCongr f) _ y, ← oplus_zero, ← oplus_zero, S.move_oplus, S.move_zero]
    have h := isSlice complete y
    refine (isSlice complete _).eq (by rw [k, h.pair_self, S.size_move]) ?_
    obtain ⟨w, a⟩ : ∃ w, S.move e w = slice (S.move (e.prodCongr f) y) := ⟨_, S.move_symm_move e.symm _⟩
    rw [← a, k, S.pair_move]
    exact h.le_pair w
  dist_slice {Ω B} _ _ _ _ y z := by
    have h := isSlice complete y
    have k := isSlice complete z
    have a := quadrilateral (fst.flag (slice y)) (fst.flag (slice z)) y z
    rw [dist_flag, h.pair_self, k.pair_self] at a
    have b : dist (slice y) (slice z) ^ 2 ≤ dist (slice y) (slice z) * dist y z := by
      linarith [dist_sq_eq (slice y) (slice z), h.le_pair (slice z), k.le_pair (slice y), GaussianFoundations.Flag.pair_comm (slice y) (slice z)]
    by_contra! c
    nlinarith only [b, c, dist_nonneg (x := y) (y := z)]
  len_slice y := (isSlice complete y).len_eq

end FiniteCoverTheory.DivisibilityMarkings.Completion
