import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.RoundedErrors

noncomputable section
namespace FiniteCoverTheory.Cost.Tests
open Entropy Real

variable {a E E₀ W : ℕ} {Ω U I X α : Type} {A : Arr a} {ζ : ℂ} {b B : ℝ} {u : U → I → ℕ} {d : U → I → Coord a → ℤ}

structure Mild (a : ℕ) (ζ : ℂ) (B : ℝ) : Prop where
  ne : ζ ≠ 0
  le : ‖(monom ζ : Arr a)‖ ≤ B / 50
  inv : ‖(monom ζ⁻¹ : Arr a)‖ ≤ B / 50

theorem Mild.ge (h : Mild a ζ B) : 50 ≤ B := by
  have := (abs_coord_le _ origin).trans h.le
  rw [coord_monom, abs_one] at this; linarith

def IsShift (ζ : ℂ) (E : ℕ) (u : U → I → ℕ) (d : U → I → Coord a → ℤ) : Prop :=
  ∀ s i c, |d s i c - E ^ 2 * (u s i * coord (monom ζ⁻¹) c)| ≤ 2

def goal (d : U → I → Coord a → ℤ) (s : U × DigitLevelRegister I a E) : DigitLevelRegister I a E := s.2 - fun i => Vec.of (d s.1 i)

def offset (ζ : ℂ) (u : U → I → ℕ) (s : U × DigitLevelRegister I a E) (i : I) : Arr a := s.2.vec i - (u s.1 i : ℝ) • monom ζ⁻¹

theorem vec_sub_vec (ζ : ℂ) (u : U → I → ℕ) (s s' : U × DigitLevelRegister I a E) (i) :
    s.2.vec i - s'.2.vec i = offset ζ u s i - offset ζ u s' i + ((u s.1 i : ℝ) - u s'.1 i) • monom ζ⁻¹ := by simp only [offset, sub_smul]; abel

theorem abs_word_sub (h : ∀ s i, u s i < W) (s s' i) : |(u s i : ℝ) - u s' i| ≤ W :=
  abs_sub_le_of_nonneg_of_le (by simp) (by exact_mod_cast (h s i).le) (by simp) (by exact_mod_cast (h s' i).le)

theorem Mild.offset_le (m : Mild a ζ B) (h : ∀ s i, u s i < W) (s s' : U × DigitLevelRegister I a E) (i) :
    ‖offset ζ u s i - offset ζ u s' i‖ ≤ ‖s.2.vec i - s'.2.vec i‖ + W * (B / 50) := by
  grw [eq_sub_of_add_eq (vec_sub_vec ζ u s s' i).symm, norm_sub_le (_ - _), norm_smul, Real.norm_eq_abs, abs_word_sub h, m.inv]

variable [Fintype I] [NeZero E]

namespace IsShift
variable [Fintype Ω] {k : Ω → α} {R : Ω → Ω → Prop} (h : IsShift ζ E u d)
include h

theorem abs_le (s s' : U × DigitLevelRegister I a E) (i c) :
    |(((s.2 i c).val - d s.1 i c : ℤ) - ((s'.2 i c).val - d s'.1 i c : ℤ) : ℝ) - E ^ 2 * coord (offset ζ u s i - offset ζ u s' i) c| ≤ 4 := by
  refine le_of_eq_of_le ?_ ((abs_sub _ _).trans ((add_le_add (h s'.1 i c) (h s.1 i c)).trans_eq (by norm_num)))
  have := NeZero.ne (E : ℝ)
  simp only [offset, DigitLevelRegister.vec, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Vec.coord_array_eq_val, Int.cast_sub, Int.cast_natCast]
  congr 1; field_simp; ring

theorem offset_le {s s' : U × DigitLevelRegister I a E} {i} (e : ∀ c, ((s.2 i c).val - d s.1 i c : ℤ) = (s'.2 i c).val - d s'.1 i c) :
    ‖offset ζ u s i - offset ζ u s' i‖ ≤ 8 / E ^ 2 := (norm_le_of_coord (r := 4 / E ^ 2) fun c => by
  have := h.abs_le s s' i c
  rwa [e, sub_self, zero_sub, abs_neg, abs_mul, abs_sq, ← le_div_iff₀' (by have := NeZero.pos E; positivity)] at this).trans_eq (by ring)

theorem near_offset (m : Mild a ζ B) (w : ∀ s i, u s i < E) (f : Ω → U × DigitLevelRegister I a E) (n : Near k b R) (e : ∀ s s', R s s' → goal d (f s) = goal d (f s')) :
    Near k (b + carry I (Coord a) B) fun s s' => R s s' ∧ ∀ i, ‖offset ζ u (f s) i - offset ζ u (f s') i‖ ≤ 8 / E ^ 2 := by
  have E1 : (1 : ℝ) ≤ E := by exact_mod_cast NeZero.pos E
  have := m.ge
  refine (n.shrink (δ := E ^ 3) (fun s i c => (((f s).2 i c).val - d (f s).1 i c : ℤ)) (by linarith) (by positivity) fun s s' _ i c => ?_).impl
    fun s s' x => ⟨x.1, fun i => h.offset_le fun c => sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (m := (E ^ 3 : ℕ)) ?_ (by exact_mod_cast x.2 i c))⟩
  · grw [sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub _ _).trans (h.abs_le (f s) (f s') i c)), abs_mul, abs_sq, abs_coord_le, m.offset_le w, norm_sub_le,
      DigitLevelRegister.norm_le, DigitLevelRegister.norm_le]
    nlinarith [one_le_pow₀ E1 (n := 3)]
  · rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simpa [goal] using congr($(e s s' x.1) i c).symm

theorem near_goal (f : Ω → U × DigitLevelRegister I a E) (n : Near k b R) (p : 8 ≤ B) (e : ∀ s s', R s s' → ∀ i, ‖offset ζ u (f s) i - offset ζ u (f s') i‖ ≤ B / 2 / E ^ 2) :
    Near k (b + carry I (Coord a) B) fun s s' => R s s' ∧ goal d (f s) = goal d (f s') := by
  refine (n.int (fun s i c => ((f s).2 i c).val - d (f s).1 i c) (by linarith) fun s s' x i c => ?_).impl fun s s' x => ⟨x.1, funext₂ fun i c => ?_⟩
  · grw [sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub _ _).trans (h.abs_le (f s) (f s') i c)), abs_mul, abs_sq, abs_coord_le, e s s' x,
      mul_div_cancel₀ _ (by simp [NeZero.ne])]
    linarith
  · have e (s : U × DigitLevelRegister I a E) : goal d s i c = ((s.2 i c).val - d s.1 i c : ℤ) := by simp [goal]
    rw [e, e]; exact congrArg _ congr($(x.2) i c)

end IsShift

def halves (W : ℕ) (u : U → I → ℕ) (s : U) (i : I × Bool) : ℕ := bif i.2 then u s i.1 / W else u s i.1 % W

theorem halves_lt (p : 0 < W) (h : ∀ s i, u s i < W ^ 2) : ∀ s i, halves W u s i < W
  | s, (i, true) => Nat.div_lt_of_lt_mul (sq W ▸ h s i)
  | _, (_, false) => Nat.mod_lt _ p

abbrev Core (U I X : Type) (a E E₀ : ℕ) := ((U × DigitLevelRegister I a E) × X) × DigitLevelRegister (I × Bool) a E₀

def link (W : ℕ) (s : Core U I X a E E₀) (i : I) : Arr a := s.1.1.2.vec i - (W : ℝ) • s.2.vec (i, true) - s.2.vec (i, false)
def linkWord (W : ℕ) (s : Core U I X a E E₀) (i : I) (c : Coord a) : ZMod (W ^ 2) := ⌊coord (link W s i) c⌋
def linkVar (W : ℕ) (s : Core U I X a E E₀) (i : I) (c : Coord a) : ℤ := ⌊W * coord (link W s i) c⌋
def bothGoals (d₀ : U → I × Bool → Coord a → ℤ) (d : U → I → Coord a → ℤ) (s : Core U I X a E E₀) := (goal d₀ (s.1.1.1, s.2), goal d s.1.1, s.1.2)
def goalBox (d₀ : U → I × Bool → Coord a → ℤ) (A : Arr a) (W : ℕ) (hi : X → α) (s : Core U I X a E E₀) :=
  (goal d₀ (s.1.1.1, s.2), box A (W ^ 2) E s.1.1.2.vec, hi s.1.2)

theorem Mild.err_le (m : Mild a ζ B) (p : 0 < W) (l : W ^ 2 ≤ E₀) {s s' : Core U I X a E E₀} (e : linkVar W s = linkVar W s')
    (h : ∀ i, ‖err (monom ζ) (s.2.vec i - s'.2.vec i)‖ ≤ 3 / E₀) (i) : ‖err (monom ζ) (s.1.1.2.vec i - s'.1.1.2.vec i)‖ ≤ B / W := by
  have k : ‖link W s i - link W s' i‖ ≤ 2 * (1 / W) := norm_le_of_coord fun c => by
    have := (Int.abs_sub_lt_one_of_floor_eq_floor congr($e i c)).le
    rwa [← mul_sub, abs_mul, Nat.abs_cast, ← le_div_iff₀' (by positivity), ← Pi.sub_apply, ← map_sub] at this
  have W1 : (1 : ℝ) ≤ W := by exact_mod_cast p
  have := m.ge
  rw [show s.1.1.2.vec i - s'.1.1.2.vec i = link W s i - link W s' i + (W : ℝ) • (s.2.vec (i, true) - s'.2.vec (i, true)) +
    (s.2.vec (i, false) - s'.2.vec (i, false)) by simp only [link, smul_sub]; abel, map_add, map_add, map_smul]
  grw [norm_add₃_le, norm_smul, h, h, norm_err_le, k, m.le, ← l, Real.norm_natCast]
  push_cast; field_simp; nlinarith

structure Linked (ζ : ℂ) (B : ℝ) (W E E₀ : ℕ) (u : U → I → ℕ) (d₀ : U → I × Bool → Coord a → ℤ) (d : U → I → Coord a → ℤ) : Prop where
  mild : Mild a ζ B
  pos : 0 < W
  lt (s i) : u s i < W ^ 2
  low : W ≤ E₀
  up : W ^ 2 ≤ E
  big : B ≤ E
  shift₀ : IsShift ζ E₀ (halves W u) d₀
  shift : IsShift ζ E u d

namespace Linked
variable [NeZero E₀] [Fintype U] [Fintype X] [DecidableEq I] {d₀ : U → I × Bool → Coord a → ℤ} (h : Linked ζ B W E E₀ u d₀ d)
include h

theorem near_link {k : Core U I X a E E₀ → α} (e : ∀ s s', k s = k s' → goal d₀ (s.1.1.1, s.2) = goal d₀ (s'.1.1.1, s'.2)) :
    Near k (2 * carry I (Coord a) B) fun s s' => k s = k s' ∧ ∀ i, ‖link W s i - link W s' i - (offset ζ u s.1.1 i - offset ζ u s'.1.1 i)‖ ≤ 16 / W := by
  refine ((h.shift₀.near_offset h.mild (fun s i => (halves_lt h.pos h.lt s i).trans_le h.low) _ (.refl k) e).mono
    (le_of_eq (by simp [carry]; ring))).impl fun s s' x => ⟨x.1, fun i => ?_⟩
  have W1 : (1 : ℝ) ≤ W := by exact_mod_cast h.pos
  have := h.pos
  have e (s : Core U I X a E E₀) : link W s i =
      offset ζ u s.1.1 i - (W : ℝ) • offset ζ (halves W u) (s.1.1.1, s.2) (i, true) - offset ζ (halves W u) (s.1.1.1, s.2) (i, false) := by
    have : (u s.1.1.1 i : ℝ) = W * halves W u s.1.1.1 (i, true) + halves W u s.1.1.1 (i, false) := by exact_mod_cast (Nat.div_add_mod ..).symm
    simp only [link, offset, this]; module
  calc _ = ‖(W : ℝ) • (offset ζ (halves W u) (s.1.1.1, s.2) (i, true) - offset ζ (halves W u) (s'.1.1.1, s'.2) (i, true)) +
        (offset ζ (halves W u) (s.1.1.1, s.2) (i, false) - offset ζ (halves W u) (s'.1.1.1, s'.2) (i, false))‖ := by
        rw [← norm_neg, e, e]; congr 1; module
    _ ≤ _ := by grw [norm_add_le, norm_smul, x.2, x.2, ← h.low, Real.norm_natCast]; field_simp; linarith

theorem near_both : Near (bothGoals (X := X) (E := E) (E₀ := E₀) d₀ d) (3 * carry I (Coord a) B) fun s s' => ∀ i,
    ‖offset ζ u s.1.1 i - offset ζ u s'.1.1 i‖ ≤ 8 / E ^ 2 ∧ ‖link W s i - link W s' i‖ ≤ 24 / W := by
  refine ((h.shift.near_offset h.mild (fun s i => (h.lt s i).trans_le h.up) (fun s : Core U I X a E E₀ => s.1.1)
    (h.near_link (k := bothGoals d₀ d) fun _ _ e => congr($e.1))
    fun _ _ e => congrArg (·.2.1) e.1).mono (by linarith)).impl fun s s' x i => ⟨x.2 i, ?_⟩
  have : (W : ℝ) ≤ E ^ 2 := by exact_mod_cast ((Nat.le_self_pow (by simp) _).trans h.up).trans (Nat.le_self_pow (by simp) _)
  have p := h.pos
  grw [norm_le_insert' _ (offset ζ u s.1.1 i - offset ζ u s'.1.1 i), x.1.2, x.2, ← this]; exact le_of_eq (by ring)

theorem given_forced {Q v r} (k : IsError (E := E) Q (DigitLevelRegister.vec (I := I) (a := a) (E := E)) ζ v r) :
    given (fun s : Core U I X a E E₀ => (linkVar W s, v s.1.1.2)) (bothGoals d₀ d) ≤ 5 * carry I (Coord a) B := by
  have B0 := h.mild.ge; have p := h.pos; have := NeZero.pos E
  have n := (h.near_both (X := X)).floor (B := B) (fun s i c => W * coord (link W s i) c) (by linarith) fun s s' x i c => by
    grw [← mul_sub, abs_mul, Nat.abs_cast, coord_sub_le, (x i).2, mul_div_cancel₀ _ (by positivity)]; linarith
  have n := n.int (B := B) (fun s => v s.1.1.2) (by linarith) fun s s' x i c => (k.ge (by
    rw [vec_sub_vec ζ u s.1.1 s'.1.1, map_add, map_smul, err_monom_inv h.mild.ne, smul_zero, add_zero]
    grw [norm_err_le, (x.1 i).1, h.mild.le]; field_simp; linarith [h.big]) c).trans (by linarith)
  exact (n.given_le fun s s' x => Prod.ext (funext₂ x.1.2) x.2).trans_eq (by ring)

variable (hi : X → α) (r : Rounds E A ζ)
include r

theorem join_le : given (fun s : Core U I X a E E₀ => (linkWord W s, goalBox d₀ A W hi s)) (bothGoals d₀ d) ≤ 10 * carry I (Coord a) B := by
  have B0 := h.mild.ge; have big := h.big
  have W1 : (1 : ℝ) ≤ W := by exact_mod_cast h.pos
  have l := ((h.near_both (X := X)).floor (B := B) (fun s i => coord (link W s i)) (by linarith) fun s s' x i c => by
    grw [coord_sub_le, (x i).2, ← W1]; linarith).given_le (k' := linkWord W) fun s s' x => funext₂ fun i c => congrArg Int.cast (x.2 i c)
  have b := near_box (ω := fun s : Core U I X a E E₀ => s.1.1.2.vec) (W := W ^ 2) (B := B) (B' := B / 2) (fun _ => DigitLevelRegister.norm_le _) r (one_le_pow₀ W1)
    (by linarith) h.near_both (by linarith) (by linarith) fun s s' x i => by
      have n : ‖monom ζ * (s.1.1.2.vec i - s'.1.1.2.vec i) - ((u s.1.1.1 i : ℝ) - u s'.1.1.1 i) • 1‖ ≤ B / 50 * 8 / E ^ 2 := by
        rw [vec_sub_vec ζ u s.1.1 s'.1.1, mul_add, mul_smul_comm, monom_mul_inv h.mild.ne, add_sub_cancel_right, mul_div_assoc]
        exact norm_mul_le_of h.mild.le (x i).1
      refine ⟨?_, _, ?_, n.trans (by gcongr; linarith)⟩
      · grw [norm_le_insert' _ (((u s.1.1.1 i : ℝ) - u s'.1.1.1 i) • 1), n, norm_smul, norm_one, Real.norm_eq_abs, abs_word_sub h.lt,
          ← (by linarith : (1 : ℝ) ≤ E)]
        push_cast; nlinarith [one_le_pow₀ W1 (n := 2)]
      · simp only [sub_smul, Nat.cast_smul_eq_nsmul]; exact sub_mem (nsmul_mem (one_mem _) _) (nsmul_mem (one_mem _) _)
  refine ((((Near.of_given l).and (.of_given b)).and (.refl _)).given_le fun s s' x => ?_).trans_eq (by ring)
  exact Prod.ext x.1.1 (Prod.ext congr($(x.2).1) (Prod.ext x.1.2 congr(hi $(x.2).2.2)))

theorem le_join : given (bothGoals d₀ d) (fun s : Core U I X a E E₀ => (linkWord W s, goalBox d₀ A W hi s)) ≤
    5 * carry I (Coord a) B + given (fun s : Core U I X a E E₀ => s.1.2) (hi ·.1.2) := by
  have B0 := h.mild.ge; have big := h.big
  have W1 : (1 : ℝ) ≤ W := by exact_mod_cast h.pos
  have W2 := one_le_pow₀ W1 (n := 2)
  have box {s s' : Core U I X a E E₀} (e : (linkWord W s, goalBox d₀ A W hi s) = (linkWord W s', goalBox d₀ A W hi s')) :=
    inBox_of_eq (ω := DigitLevelRegister.vec) DigitLevelRegister.norm_le r W2 (by linarith) congr($e.2.2.1)
  have undo {x : Arr a} {c} (l : ‖monom ζ * x‖ ≤ c) : ‖x‖ ≤ B / 50 * c := by
    simpa only [← mul_assoc, monom_inv_mul h.mild.ne, one_mul] using norm_mul_le_of h.mild.inv l
  have w : 16 / (W : ℝ) ≤ 16 := div_le_self (by simp) W1
  have n := h.near_link (k := fun s : Core U I X a E E₀ => (linkWord W s, goalBox d₀ A W hi s)) fun _ _ e => congr($e.2.1)
  have n := n.shrink (B := B) (δ := W ^ 2) (fun s i c => ⌊coord (link W s i) c⌋) (by linarith) (by positivity) fun s s' x i c => by
    grw [abs_floor_sub_floor, coord_sub_le, norm_le_insert' _ (offset ζ u s.1.1 i - offset ζ u s'.1.1 i), x.2, h.mild.offset_le h.lt, undo (box x.1 i).le, w]
    push_cast; nlinarith
  have n := n.shrink (B := B) (fun s i => coord (monom ζ * offset ζ u s.1.1 i)) (by linarith) (half_pos one_pos) fun s s' x i c => by
    have : ‖link W s i - link W s' i‖ ≤ 2 * 1 := norm_le_of_coord fun c => by
      rw [map_sub]
      exact (Int.abs_sub_lt_one_of_floor_eq_floor (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd
        ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 congr($(x.1.1).1 i c).symm) (by exact_mod_cast x.2 i c)))).le
    grw [coord_sub_le, ← mul_sub, norm_mul_le, h.mild.le, norm_le_insert (link W s i - link W s' i), x.1.2, this, w]; linarith
  have n := h.shift.near_goal (B := B) (·.1.1) n (by linarith) fun s s' x i => by
    obtain ⟨_, mem, near⟩ := (box x.1.1.1 i).near
    obtain ⟨z, rfl⟩ := mem_lattice.1 mem
    refine (undo (norm_le_of_coord (r := 3 / E ^ 2) fun c => ?_)).trans (by simp only [← mul_div_assoc]; gcongr; linarith)
    rw [vec_sub_vec ζ u s.1.1 s'.1.1, mul_add, mul_smul_comm, monom_mul_inv h.mild.ne] at near
    rw [mul_sub, map_sub]
    obtain ⟨o, e⟩ := mem_lattice.1 (one_mem (lattice a))
    refine (abs_le_abs_sub_int (x.2 i c) (z c - (u s.1.1.1 i - u s'.1.1.1 i) * o c)).trans (le_of_eq_of_le ?_ ((coord_sub_le _ _ c).trans near))
    simp only [e, mul_sub, map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, coord_ofInt, smul_eq_mul]; push_cast; congr 1; ring
  have g : given (fun s : Core U I X a E E₀ => s.1.2) (fun s => (linkWord W s, goalBox d₀ A W hi s)) ≤ given (fun s : Core U I X a E E₀ => s.1.2) (hi ·.1.2) :=
    given_mono (fun _ _ _ e => e) fun _ _ e => congrArg (·.2.2.2) e
  exact ((n.and (.of_given g)).given_le (k' := bothGoals d₀ d) fun s s' x => Prod.ext (congrArg (·.2.1) x.1.1.1.1.1) (Prod.ext x.1.2 x.2)).trans_eq (by ring)

end Linked
end FiniteCoverTheory.Cost.Tests
