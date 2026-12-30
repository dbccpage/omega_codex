import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.Neutral
import Gln.GaussianModel.FiniteCovers.Algebraicity.Averages.Basic
import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.TameSums
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
open FiniteCoverTheory.Shtuka₂ FiniteCoverTheory.Flags Filter

namespace FiniteCoverTheory.DivisibilityMarkings
open Av

structure Av.HeightLE {G : Type} {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [Preaverages G L] (y : GaussianFoundations.Flag L) (r : ℝ) : Prop where
  ne_top : height y ≠ ⊤
  le : (height y).toReal ≤ r

namespace Av.HeightLE
variable {G : Type} {Split : ℕ → Prop} {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [inst : Averages G Split L] {y z : GaussianFoundations.Flag L} {r s t : ℝ}
include inst

theorem nonneg (h : HeightLE y r) : 0 ≤ r := ENNReal.toReal_nonneg.trans h.le
theorem mono (h : HeightLE y r) (le : r ≤ s) : HeightLE y s := ⟨h.1, h.2.trans le⟩

theorem of_le_add {a b : ENNReal} (le : height y ≤ a + b) (h : a ≠ ⊤) (k : b ≠ ⊤) (hr : a.toReal ≤ r) (hs : b.toReal ≤ s) :
    HeightLE y (r + s) :=
  ⟨ne_top_of_le_ne_top (by simp [h, k]) le, (ENNReal.toReal_le_add le h k).trans (add_le_add hr hs)⟩

protected theorem dil (h : HeightLE y r) (ht : 0 ≤ t) : HeightLE ((t : ℝ) • y) (t * r) :=
  ⟨height_dil_ne_top h.1 ht, by
    rw [height_dil _ ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht]; exact mul_le_mul_of_nonneg_left h.2 ht⟩

end Av.HeightLE

namespace Heights
variable {G : Type} {Split Good : ℕ → Prop}

def only (G : Type) {α : Type*} [Zero α] (q : ℕ) (y : α) (v : ℕ × G) : α := if v.1 = q then y else 0

theorem markedAt_only {α : Type*} [Zero α] {q : ℕ} (h : Good q) (y : α) : MarkedAt Split Good {q} (only G q y) :=
  ⟨by simpa, by simp +contextual [only], fun _ _ _ _ => rfl⟩

theorem isMarking_only {α : Type*} [Zero α] (q : ℕ) (y : α) : IsMarking Split (only G q y) :=
  (markedAt_only (Good := fun _ => True) trivial y).isMarking

theorem map_only {α β : Type*} [Zero α] [Zero β] (f : α → β) (z : f 0 = 0) (q : ℕ) (y : α) :
    (fun v => f (only G q y v)) = only G q (f y) := by
  ext v; simp [only, apply_ite f, z]

variable [Finite G] [Nonempty G]

@[simp] theorem mass_only (q : ℕ) (a : ℝ) : mass (only G q a) = a := by
  have := Fintype.ofFinite G
  rw [mass_eq_sum (A := {q}) (by simp +contextual [only])]
  simp [only]

section
variable {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [inst : Averages G Split L] {y z : GaussianFoundations.Flag L} {b c r : ℝ}
include inst

def env (b : ℝ) (y : GaussianFoundations.Flag L) : ℝ := b * ‖y‖ ^ 2 - ‖av (only G 0 ((2 * b : ℝ) • y))‖ ^ 2 / (4 * b)

theorem loc_anchor (y z : GaussianFoundations.Flag L) : loc (only G 0 y) z = GaussianFoundations.Flag.pair z y := by
  refine (congrArg mass (funext fun v => ?_)).trans (mass_only 0 _)
  unfold only
  split_ifs with h
  exacts [J_generic _ _ (h ▸ Nat.not_prime_zero), J_zero _ _]

theorem env_le_add_dist_sq (hb : 0 < b) (h : HeightLE z r) (y : GaussianFoundations.Flag L) : env b y ≤ r + b * dist z y ^ 2 := by
  have k := (deg_le (isMarking_only 0 ((2 * b : ℝ) • y)) h.1).trans (GaussianFoundations.Flag.pair_le _ _)
  rw [deg, loc_anchor, GaussianFoundations.Flag.pair_smul_right _ _ (by positivity)] at k
  have e (s : ℝ) : (2 * b * ‖z‖ - s) ^ 2 / (4 * b) = b * ‖z‖ ^ 2 - ‖z‖ * s + s ^ 2 / (4 * b) := by field_simp; ring
  have := le_of_le_of_eq (by positivity : (0 : ℝ) ≤ _) (e (‖av (only G 0 ((2 * b : ℝ) • y))‖))
  rw [env, dist_sq_eq]
  linarith [h.2]

theorem exists_heightLE_env_sub_dist_sq (hb : 0 < b) (y : GaussianFoundations.Flag L) : ∃ x, HeightLE x (env b y - b * dist x y ^ 2) := by
  have m := isMarking_only (G := G) (Split := Split) 0 ((2 * b : ℝ) • y)
  have k := deg_average m
  rw [deg, loc_anchor, GaussianFoundations.Flag.pair_smul_right _ _ (by positivity)] at k
  have p : 0 ≤ (2 * b)⁻¹ := by positivity
  refine ⟨_, (HeightLE.dil ⟨heightAverageNeTop m, le_rfl⟩ p).mono (le_of_eq ?_)⟩
  rw [env, dist_sq_eq, GaussianFoundations.Flag.norm_smul _ p, GaussianFoundations.Flag.pair_smul_left _ _ p, mul_pow, ← k]
  field_simp
  ring

theorem env_nonneg (hb : 0 < b) (y : GaussianFoundations.Flag L) : 0 ≤ env b y :=
  let ⟨_, h⟩ := exists_heightLE_env_sub_dist_sq hb y; h.nonneg.trans (sub_le_self _ (by positivity))

end

variable (W : Marked G) {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {b : ℝ}

theorem env_move (e : Ω ≃ Ω') (y : W.Flag Ω) : env b (W.move e y) = env b y := by
  rw [env, ← W.move_dil, ← map_only (W.move e) (by simp), W.average_move e (isMarking_only _ _), W.size_move, W.size_move, env]

theorem env_oplus (hb : 0 < b) (y : W.Flag Ω) (z : W.Flag Ω') : env b (W.oplus y z) = env b y + env b z := by
  have e : only G 0 ((2 * b : ℝ) • W.oplus y z) = fun v => W.oplus (only G 0 ((2 * b : ℝ) • y) v) (only G 0 ((2 * b : ℝ) • z) v) := by
    funext v; unfold only; split_ifs <;> simp [W.dil_oplus]
  simp only [env, e]
  rw [W.average_oplus (isMarking_only _ _) (isMarking_only _ _), W.size_oplus_sq _ _ W.exact, W.size_oplus_sq _ _ W.exact,
    mean_av (isMarking_only _ _), mean_av (isMarking_only _ _), map_only GaussianFoundations.Flag.mean (by simp), map_only GaussianFoundations.Flag.mean (by simp),
    mass_only, mass_only, GaussianFoundations.Flag.mean_smul _ (by positivity), GaussianFoundations.Flag.mean_smul _ (by positivity)]
  field_simp
  ring

theorem env_pi (hb : 0 < b) (y : ℕ → W.Flag Ω) (n : ℕ) : env b (W.pi y n) = ∑ j ∈ .range n, env b (y j) := by
  induction n with
  | zero =>
    refine le_antisymm ((env_le_add_dist_sq hb (z := 0) (r := 0) ⟨by simp, by simp⟩ _).trans ?_) (env_nonneg hb _)
    simp [System.pi]
  | succ n ih => rw [System.pi, env_move, env_oplus W hb, ih, Finset.sum_range_succ_comm]

end Heights

namespace Fibre
open Heights
variable {I : Index} {G : Type} {W : Ground G} {Ω Ω' : Space I} {A B : FinAb I} {ξ ξ' h t : I → ℝ} {H H' a : I.K}

def Flag.FlagTrueHeightLE (Y : (W.generic I).Flag Ω) (ξ : I → ℝ) (H : I.K) : Prop :=
  ∃ (y : ∀ i, W.Flag (Ω i)) (h : I → ℝ), Y.RepresentsFlag y ∧ I.IsTameRepresentative h H ∧ ∀ᶠ i in I.𝒰, HeightLE (y i) (h i * (Real.exp (ξ i) * I.U i))

def State.StateTrueHeightLE (Y : (W.generic I).State A) (ξ : I → ℝ) (H : I.K) : Prop := Y.flag.FlagTrueHeightLE ξ H

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Heights.unit_pos (ξ : I → ℝ) (i : I) : 0 < Real.exp (ξ i) * I.U i := mul_pos (Real.exp_pos _) (I.U_pos i)

variable [Group G] [Finite G]

namespace Flag
variable {Y Y' : (W.generic I).Flag Ω} {Z : (W.generic I).Flag Ω'} {y : ∀ i, W.Flag (Ω i)}

theorem RepresentsFlag.ht_zero (h : Y.RepresentsFlag y) (k : ∀ᶠ i in I.𝒰, Av.Neutral (y i)) : Y.FlagTrueHeightLE ξ 0 :=
  ⟨y, _, h, I.is_zero, k.mono fun _ k => ⟨height_ne_top k, by simp [height_neutral k]⟩⟩

theorem Neutral.ht (h : Y.Neutral) : Y.FlagTrueHeightLE ξ 0 := let ⟨_, a, b⟩ := h; a.ht_zero (.of_forall b)

theorem FlagTrueHeightLE.nonneg : Y.FlagTrueHeightLE ξ H → 0 ≤ H := fun ⟨_, _, _, r, k⟩ =>
  I.is_zero.le r (k.mono fun i k => nonneg_of_mul_nonneg_left k.nonneg (unit_pos ξ i))

theorem FlagTrueHeightLE.mono (h : Y.FlagTrueHeightLE ξ H) (le : H ≤ H') : Y.FlagTrueHeightLE ξ H' :=
  let ⟨y, _, s, r, k⟩ := h
  ⟨y, _, s, max_eq_right le ▸ r.max H'.is_out,
    k.mono fun i k => k.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (unit_pos ξ i).le)⟩

theorem FlagTrueHeightLE.add : Y.FlagTrueHeightLE ξ H → Y'.FlagTrueHeightLE ξ H' → (Y + Y').FlagTrueHeightLE ξ (H + H') := fun ⟨_, _, s, r, k⟩ ⟨_, _, s', r', k'⟩ =>
  ⟨_, _, s.add s', r.add r', (k.and k').mono fun _ ⟨k, k'⟩ =>
    (HeightLE.of_le_add (height_add_le₂ _ _) k.1 k'.1 k.2 k'.2).mono (add_mul ..).ge⟩

theorem FlagTrueHeightLE.oplus : Y.FlagTrueHeightLE ξ H → Z.FlagTrueHeightLE ξ H' → (Y.oplus Z).FlagTrueHeightLE ξ (H + H') := fun ⟨_, _, s, r, k⟩ ⟨_, _, s', r', k'⟩ =>
  ⟨_, _, s.oplus s', r.add r', (k.and k').mono fun _ ⟨k, k'⟩ =>
    (HeightLE.of_le_add (W.height_oplus _ _) k.1 k'.1 k.2 k'.2).mono (add_mul ..).ge⟩

theorem FlagTrueHeightLE.smul (h : Y.FlagTrueHeightLE ξ H) (p : 0 ≤ a) : (a • Y).FlagTrueHeightLE ξ (a * H) :=
  let ⟨_, _, s, r, k⟩ := h
  ⟨_, _, s.smul a.is_out, a.is_out.mul r, (k.and (Index.K.out_nonneg p)).mono fun _ ⟨k, p⟩ => (k.dil p).mono (mul_assoc ..).ge⟩

theorem FlagTrueHeightLE.move (h : Y.FlagTrueHeightLE ξ H) (e : ∀ i, Ω i ≃ Ω' i) : (Y.move e).FlagTrueHeightLE ξ H :=
  let ⟨y, _, s, r, k⟩ := h
  ⟨fun i => W.move (e i) (y i), _, s.move e, r, k.mono fun i k => ⟨W.height_move (e i) _ ▸ k.1, W.height_move (e i) _ ▸ k.2⟩⟩

theorem FlagTrueHeightLE.unit (h : Y.FlagTrueHeightLE ξ' H) (pos : 0 < a) (e : I.IsTameRepresentative (fun i => ξ' i - ξ i) a.log) : Y.FlagTrueHeightLE ξ (a * H) := by
  obtain ⟨y, h, s, r, k⟩ := h
  have e := e.exp fun n => (mul_le_mul_of_nonneg_left (le_abs_self _) n.cast_nonneg).trans (a.mul_log_le_logU n)
  rw [Index.K.exp_log pos] at e
  refine ⟨y, _, s, e.mul r, k.mono fun i k => k.mono (le_of_eq ?_)⟩
  rw [Real.exp_sub]
  field_simp

def _root_.FiniteCoverTheory.DivisibilityMarkings.Heights.soft (ξ t : I → ℝ) (y : ∀ i, W.Flag (Ω i)) (i : I) : ℝ :=
  env (Real.exp (ξ i) * t i) (y i) / (Real.exp (ξ i) * I.U i)

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Heights.soft_nonneg {i} (p : 0 < t i) : 0 ≤ soft ξ t y i :=
  div_nonneg (env_nonneg (by positivity) _) (unit_pos ξ i).le

theorem FlagTrueHeightLE.soft_le (k : Y.FlagTrueHeightLE ξ H) (s : Y.RepresentsFlag y) :
    ∃ h d, I.IsTameRepresentative h H ∧ I.Tiny d ∧ ∀ᶠ i in I.𝒰, ∀ t, 0 < t i → soft ξ t y i ≤ h i + t i * d i := by
  obtain ⟨z, h, s', r, k⟩ := k
  refine ⟨h, _, r, (s'.eq_iff s).1 rfl, k.mono fun i k t p => (div_le_iff₀ (unit_pos ξ i)).2 ?_⟩
  refine (env_le_add_dist_sq (by positivity) k _).trans_eq ?_
  have := I.U_pos i
  field_simp

theorem FlagTrueHeightLE.exists_soft (k : Y.FlagTrueHeightLE ξ H) (s : Y.RepresentsFlag y) :
    ∃ t h : I → ℝ, (∀ i, 0 < t i) ∧ (I.Tiny fun i => (t i)⁻¹) ∧ I.IsTameRepresentative h H ∧ ∀ᶠ i in I.𝒰, soft ξ t y i ≤ h i := by
  obtain ⟨h, d, r, ⟨c, pos, hd⟩, k⟩ := k.soft_le s
  have p (i) := Real.rpow_pos_of_pos (I.U_pos i) (c / 2)
  have e := I.tiny_rpow (half_pos pos)
  refine ⟨_, _, p, by simpa only [Real.rpow_neg (I.U_pos _).le] using e, add_zero H ▸ r.add (Index.is_zero_iff.2 e), ?_⟩
  filter_upwards [k, hd] with i k hd
  refine (k _ (p i)).trans ?_
  rw [show -(c / 2) = c / 2 + -c by ring, Real.rpow_add (I.U_pos i)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hd) (p i).le)

theorem RepresentsFlag.ht_of_soft (s : Y.RepresentsFlag y) (p : ∀ i, 0 < t i) (e : I.Tiny fun i => (t i)⁻¹) (r : I.IsTameRepresentative h H)
    (le : ∀ᶠ i in I.𝒰, soft ξ t y i ≤ h i) : Y.FlagTrueHeightLE ξ H := by
  choose x hx using fun i => exists_heightLE_env_sub_dist_sq (mul_pos (Real.exp_pos (ξ i)) (p i)) (y i)
  replace le := le.mono fun i => (div_le_iff₀ (unit_pos ξ i)).1
  refine ⟨x, h, s.of_near ((r.tame.mul_tiny e).of_le (le.mono fun i le => ?_)), r, le.mono fun i le => ?_⟩
  · have := I.U_pos i
    rw [abs_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_div_iff₀ this (p i), dist_comm]
    exact le_of_mul_le_mul_left (by linarith [(hx i).nonneg]) (Real.exp_pos (ξ i))
  · exact (hx i).mono ((sub_le_self _ (by have := p i; positivity)).trans le)

theorem FlagTrueHeightLE.soft_lt (k : Y.FlagTrueHeightLE ξ H) (s : Y.RepresentsFlag y) (p : ∀ i, 0 < t i) (e : I.Tame t) (r : I.IsTameRepresentative h H') (lt : H < H') :
    ∀ᶠ i in I.𝒰, soft ξ t y i ≤ h i := by
  obtain ⟨g, d, q, hd, k⟩ := k.soft_le s
  filter_upwards [k, (q.add (Index.is_zero_iff.2 (e.mul_tiny hd))).eventually_lt r (by simpa)] with i k l
  exact (k t (p i)).trans l.le

theorem RepresentsFlag.ht_of_forall (s : Y.RepresentsFlag y) (r : I.IsTameRepresentative h H)
    (k : ∀ t a, I.IsTameRepresentative t a → 0 < a → (∀ i, 0 < t i) → ∀ᶠ i in I.𝒰, soft ξ t y i ≤ h i + (t i)⁻¹) : Y.FlagTrueHeightLE ξ H := by
  have : ∀ _ : I, Nonempty {t : ℝ // 1 ≤ t} := fun _ => ⟨1, le_rfl⟩
  obtain ⟨c, pos, k⟩ := Index.overspill (I := I) (J := fun _ => {t : ℝ // 1 ≤ t}) (φ := fun _ t => t.1)
    (Q := fun i t => soft ξ (fun _ => t.1) y i ≤ h i + t.1⁻¹) fun t e =>
    k _ _ e.is (one_pos.trans_le (I.is_one.le e.is (.of_forall fun i => (t i).2))) fun i => one_pos.trans_le (t i).2
  have p (i) := Real.rpow_pos_of_pos (I.U_pos i) c
  have e := I.tiny_rpow pos
  simp only [Real.rpow_neg (I.U_pos _).le] at e
  exact s.ht_of_soft p e (add_zero H ▸ r.add (Index.is_zero_iff.2 e))
    (k.mono fun i k => k ⟨_, Real.one_le_rpow (I.one_le i) pos.le⟩ (abs_of_pos (p i)).le)

theorem FlagTrueHeightLE.of_oplus (k : (Y.oplus Z).FlagTrueHeightLE ξ H) : ∃ H₁ H₂, Y.FlagTrueHeightLE ξ H₁ ∧ Z.FlagTrueHeightLE ξ H₂ ∧ H₁ + H₂ ≤ H := by
  obtain ⟨t, h, p, e, r, k⟩ := k.exists_soft (Y.is_out.oplus Z.is_out)
  replace k : ∀ᶠ i in I.𝒰, soft (W := W) ξ t Y.out i + soft (W := W) ξ t Z.out i ≤ h i := k.mono fun i k =>
    le_of_eq_of_le ((add_div ..).symm.trans (congrArg (· / _) (env_oplus W.toMarked (mul_pos (Real.exp_pos _) (p i)) _ _).symm)) k
  have a := (r.tame.of_le (k.mono fun i k =>
    (abs_of_nonneg (soft_nonneg (p i))).trans_le (le_of_add_le_of_nonneg_left k (soft_nonneg (p i))))).is
  have b := (r.tame.of_le (k.mono fun i k =>
    (abs_of_nonneg (soft_nonneg (p i))).trans_le (le_of_add_le_of_nonneg_right k (soft_nonneg (p i))))).is
  exact ⟨_, _, Y.is_out.ht_of_soft p e a (.of_forall fun _ => le_rfl), Z.is_out.ht_of_soft p e b (.of_forall fun _ => le_rfl),
    (a.add b).le r k⟩

end Flag

namespace State
variable {Y Y' : (W.generic I).State A} {Z : (W.generic I).State B}

theorem ht_neutral {y : ∀ i, W.Flag (A i)} (h : Y.RepresentsState y) (k : ∀ᶠ i in I.𝒰, Av.Neutral (y i)) : Y.StateTrueHeightLE ξ 0 := Flag.RepresentsFlag.ht_zero h k
theorem ht_bot : (⊥ : (W.generic I).State A).StateTrueHeightLE ξ 0 := neutral_bot.flag.ht
theorem ht_one : (1 : (W.generic I).State A).StateTrueHeightLE ξ 0 := neutral_one.flag.ht
theorem StateTrueHeightLE.nonneg (h : Y.StateTrueHeightLE ξ H) : 0 ≤ H := Flag.FlagTrueHeightLE.nonneg h
theorem StateTrueHeightLE.mono (h : Y.StateTrueHeightLE ξ H) (le : H ≤ H') : Y.StateTrueHeightLE ξ H' := Flag.FlagTrueHeightLE.mono h le

theorem StateTrueHeightLE.mono_scale (h : Y.StateTrueHeightLE ξ H) (le : ∀ᶠ i in I.𝒰, ξ i ≤ ξ' i) : Y.StateTrueHeightLE ξ' H := by
  obtain ⟨y, h, s, r, k⟩ := h
  refine ⟨y, h, s, r, (k.and le).mono fun i ⟨k, le⟩ => k.mono ?_⟩
  have := nonneg_of_mul_nonneg_left k.nonneg (unit_pos ξ i)
  have := I.U_pos i
  gcongr

theorem ht_unit (pos : 0 < a) (h : I.IsTameRepresentative (fun i => ξ' i - ξ i) a.log) : Y.StateTrueHeightLE ξ' H ↔ Y.StateTrueHeightLE ξ (a * H) :=
  ⟨fun k => Flag.FlagTrueHeightLE.unit k pos h, fun k =>
    (Flag.FlagTrueHeightLE.unit k (inv_pos.2 pos) (by simpa using h.neg)).mono (inv_mul_cancel_left₀ pos.ne' H).le⟩

theorem ht_closed (h : ∀ H' > H, Y.StateTrueHeightLE ξ H') : Y.StateTrueHeightLE ξ H :=
  Y.flag.is_out.ht_of_forall H.is_out fun _ _ r pos p =>
    let ⟨_, l, l'⟩ := exists_between (lt_add_of_pos_right H (inv_pos.2 pos))
    Flag.FlagTrueHeightLE.soft_lt (h _ l) Y.flag.is_out p r.tame (H.is_out.add (r.inv pos.ne')) l'

theorem StateTrueHeightLE.add (h : Y.StateTrueHeightLE ξ H) (k : Y'.StateTrueHeightLE ξ H') : (Y + Y').StateTrueHeightLE ξ (H + H') := Flag.FlagTrueHeightLE.add h k
theorem StateTrueHeightLE.smul (h : Y.StateTrueHeightLE ξ H) (k : 0 ≤ a) : (a • Y).StateTrueHeightLE ξ (a * H) := Flag.FlagTrueHeightLE.smul h k
theorem StateTrueHeightLE.prod (h : Y.StateTrueHeightLE ξ H) (k : Z.StateTrueHeightLE ξ H') : (Y.prod Z).StateTrueHeightLE ξ (H + H') := Flag.FlagTrueHeightLE.oplus h k

theorem ht_pi {n : I.N} {V : I.N → (W.generic I).State A} (h : Internal V) :
    (pi n V).StateTrueHeightLE ξ H ↔ ∃ h : I.N → I.K, Internal h ∧ (∀ j < n, (V j).StateTrueHeightLE ξ (h j)) ∧ n.sum h ≤ H := by
  obtain ⟨y, hy⟩ : ∃ y : ∀ i, ℕ → W.Flag (A i), _ := exists_is h n
  have s : (pi n V).flag.RepresentsFlag fun i => W.pi (y i) (n.out i) := is_pi h hy
  have sum {t : I → ℝ} (p : ∀ i, 0 < t i) (i) : soft (Ω := (A.pow n).toSpace) ξ t (fun i => W.pi (y i) (n.out i)) i =
      ∑ j ∈ .range (n.out i), soft ξ t (y · j) i :=
    (congrArg (· / _) (env_pi W.toMarked (mul_pos (Real.exp_pos _) (p i)) _ _)).trans (Finset.sum_div ..)
  constructor
  · intro k
    obtain ⟨t, g, p, e, r, k⟩ := Flag.FlagTrueHeightLE.exists_soft k s
    simp only [sum p] at k
    let f (i j) : ℝ := if j < n.out i then soft ξ t (y · j) i else 0
    have tame (j : I.N) : I.Tame fun i => f i (j.out i) := r.tame.of_le <| k.mono fun i k => by
      refine le_trans ?_ k
      simp only [f]
      split_ifs with l
      · rw [abs_of_nonneg (soft_nonneg (p i))]
        exact Finset.single_le_sum (f := fun j => soft ξ t (y · j) i) (fun _ _ => soft_nonneg (p i)) (Finset.mem_range.2 l)
      · exact abs_zero.trans_le (Finset.sum_nonneg fun _ _ => soft_nonneg (p i))
    refine ⟨_, ((internal_id (X := I.N)).indexedN.map f).internal_of_is fun j => (tame j).is, fun j l => ?_, ?_⟩
    · exact Flag.RepresentsFlag.ht_of_soft (hy j l) p e (tame j).is ((Index.N.lt_iff_out.1 l).mono fun i l => (ite_eq_left l).ge)
    · exact (n.is_sum fun j _ => (tame j).is).le r
        (k.mono fun i k => (Finset.sum_congr rfl fun j l => ite_eq_left (Finset.mem_range.1 l)).trans_le k)
  · rintro ⟨g, hg, k, le⟩
    obtain ⟨r, hr⟩ := n.exists_is hg
    refine Flag.FlagTrueHeightLE.mono (s.ht_of_forall (n.is_sum fun j l => hr j l.le) fun t a e pos p => ?_) le
    have n1 : 0 < n.val + 1 := add_pos_of_nonneg_of_pos n.val_nonneg one_pos
    have : ∀ᶠ i in I.𝒰, ∀ j < n.out i, soft ξ t (y · j) i ≤ r i j + (t i)⁻¹ / (n.out i + 1) := by
      refine Index.eventually_forall.2 fun j => Ultrafilter.eventually_imp.2 fun l => ?_
      have tj : I.Tame fun i => j i := n.is_out.tame.of_le (l.mono fun i l => by simpa using l.le)
      have o := Index.N.out_mk tj
      have l : .mk j tj < n := Index.N.lt_iff_out.2 ((o.and l).mono fun i h => h.1.trans_lt h.2)
      filter_upwards [o, Flag.FlagTrueHeightLE.soft_lt (k _ l) (hy _ l) p e.tame ((hr _ l.le).add ((e.inv pos.ne').div (n.is_out.add I.is_one) n1.ne'))
        (lt_add_of_pos_right _ (by positivity))] with i o k
      simpa only [soft, o] using k
    filter_upwards [this] with i k
    rw [sum p]
    refine (Finset.sum_le_sum fun j l => k j (Finset.mem_range.1 l)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_le_add_iff_left, ← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    linarith [inv_pos.2 (p i)]

theorem exists_graph_parts {φ : Fibre I} (Y : φ.State A) (f : A.Hom B) (Z : φ.State B) : ∃ b,
    (Y.flag.oplus Z.flag).move (Ω' := A.toSpace.prod B) (fun i => gate (f i)) + (φ.one A b).oplus (0 : φ.Flag B) +
      (φ.one A (-b)).oplus (0 : φ.Flag B) = (Y.pull f Z).flag.oplus (Y.map f ⊔ Z).flag := by
  obtain ⟨b, p, le⟩ := ((Y.prod Z).map ((FinAb.Hom.fst A B).prod (f.coprod (.id B)))).exists_le_smul_one
  have := parts_eq (Y := Y.pull f Z) le p fun x => ?_
  · rw [map_map, show (FinAb.Hom.snd A B).comp ((FinAb.Hom.fst A B).prod (f.coprod (.id B))) = f.coprod (.id B) from rfl,
      map_coprod, map_id, flag_shear] at this
    exact ⟨b, this⟩
  · rw [mem_pull, mem_map]
    refine ⟨fun h => ⟨FinElements.pair x (-f.app x), by simpa [mem_prod] using h, by simp⟩, fun ⟨z, h, e⟩ => ?_⟩
    obtain ⟨a, c, rfl⟩ := FinElements.exists_pair z
    obtain ⟨rfl, k⟩ : a = x ∧ f.app a + c = 0 := by simpa using e
    simpa [mem_prod, eq_neg_of_add_eq_zero_left k] using h

theorem StateTrueHeightLE.split (h : Y.StateTrueHeightLE ξ H) (f : A.Hom B) (k : Z.StateTrueHeightLE ξ H') :
    ∃ H₁ H₂, (Y.pull f Z).StateTrueHeightLE ξ H₁ ∧ (Y.map f ⊔ Z).StateTrueHeightLE ξ H₂ ∧ H₁ + H₂ ≤ H + H' := by
  obtain ⟨b, e⟩ := Y.exists_graph_parts f Z
  have n (b) := ((Flag.neutral_one (W := W) (Ω := A) b).oplus (Flag.neutral_zero (Ω := B))).ht (ξ := ξ)
  exact Flag.FlagTrueHeightLE.of_oplus (e ▸ ((((Flag.FlagTrueHeightLE.oplus h k).move _).add (n _)).add (n _)).mono (by simp))

theorem StateTrueHeightLE.map (h : Y.StateTrueHeightLE ξ H) (f : A.Hom B) : (Y.map f).StateTrueHeightLE ξ H :=
  let ⟨_, _, a, b, c⟩ := h.split f ht_bot; sup_bot_eq (Y.map f) ▸ b.mono (by linarith [a.nonneg])

theorem StateTrueHeightLE.pull (h : Y.StateTrueHeightLE ξ H) (f : A.Hom B) (k : Z.StateTrueHeightLE ξ H') : (Y.pull f Z).StateTrueHeightLE ξ (H + H') :=
  let ⟨_, _, a, b, c⟩ := h.split f k; a.mono (by linarith [b.nonneg])

end State
end Fibre
end FiniteCoverTheory.DivisibilityMarkings
