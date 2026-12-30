import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.Boxes

noncomputable section
namespace FiniteCoverTheory.Generic.Tests
open Entropy Real Cost Cost.Tests

variable {a n m E : ℕ} {Ω α β : Type} [Fintype Ω] {B δ u : ℝ} {k : Ω → α} {R R' : Ω → Ω → Prop} {A l x y : Arr a}

theorem eq_zero_of_mem (h : l ∈ lattice a) (s : ‖l‖ < 1) : l = 0 := by
  obtain ⟨z, rfl⟩ := mem_lattice.1 h
  rw [show z = 0 from funext fun c => Int.abs_lt_one_iff.1 (by
    have := (abs_coord_le _ c).trans_lt s
    rw [coord_ofInt] at this; exact_mod_cast this), map_zero]

def whole (x : Arr a) : Arr a := ofInt (intPart x)

theorem whole_mem (x : Arr a) : whole x ∈ lattice a := ofInt_mem _

theorem norm_whole_sub (x y : Arr a) : ‖whole x - whole y - (x - y)‖ ≤ 4 := by
  rw [show whole x - whole y - (x - y) = (y - whole y) - (x - whole x) by abel]
  exact (norm_sub_le_of_le (norm_sub_intPart y) (norm_sub_intPart x)).trans_eq (by norm_num)

theorem norm_le_of_intPart (p : 0 < u) (h : intPart (u⁻¹ • x) = intPart (u⁻¹ • y)) : ‖x - y‖ ≤ 2 * u := norm_le_of_coord fun c => by
  have := (Int.abs_sub_lt_one_of_floor_eq_floor congr($h c)).le
  simp only [map_smul, Pi.smul_apply, smul_eq_mul] at this
  rw [← mul_sub, abs_mul, abs_inv, abs_of_pos p, inv_mul_le_iff₀ p] at this
  simpa using this

def cr (a : ℕ) (B : ℝ) : ℝ := carry Unit (Coord a) (2 * B)

theorem cr_eq_card_mul_logb (a B) : cr a B = Fintype.card (Coord a) * logb 2 (2 * B + 2) := by simp only [cr, carry, Fintype.card_unit, Nat.cast_one, one_mul]

theorem cr_nonneg_of_nonneg (p : 0 ≤ B) : 0 ≤ cr a B := carry_nonneg (by linarith)

structure Tell (a : ℕ) (B : ℝ) (n : ℕ) (k : Ω → α) (R : Ω → Ω → Prop) : Prop where
  big : 100 ≤ B
  near : Near k (n * cr a B) R

abbrev Reg (a E : ℕ) := DigitLevelRegister Unit a E

def plus (x : Reg a E) (v : Arr a) : Reg a E := x + fun _ => Vec.of (intPart (((E : ℝ) ^ 2) • v))

namespace Tell

theorem refl (b : 100 ≤ B) (k : Ω → α) : Tell a B 0 k fun s s' => k s = k s' := ⟨b, by simpa using Near.refl k⟩

variable (h : Tell a B n k R)
include h

theorem impl (l : ∀ s s', R s s' → R' s s') : Tell a B n k R' := ⟨h.1, h.2.impl l⟩

theorem given_le {k' : Ω → β} (e : ∀ s s', R s s' → k' s = k' s') (l : n ≤ m := by norm_num) : given k' k ≤ m * cr a B :=
  (h.2.given_le e).trans (by have := cr_nonneg_of_nonneg (a := a) (B := B) (by linarith [h.1]); gcongr)

theorem succ (e : Near k (n * cr a B + carry Unit (Coord a) (2 * B)) R') : Tell a B (n + 1) k R' :=
  ⟨h.1, e.mono (by simp only [cr]; push_cast; linarith)⟩

theorem shrink (X : Ω → Arr a) (d : 0 < δ) (l : ∀ s s', R s s' → ‖X s - X s'‖ ≤ B * δ) :
    Tell a B (n + 1) k fun s s' => R s s' ∧ ‖X s - X s'‖ ≤ δ :=
  h.succ <| (h.2.shrink (I := Unit) (fun s _ => coord (X s)) (by linarith [h.1]) (half_pos d) fun s s' r _ c =>
    (coord_sub_le _ _ c).trans ((l s s' r).trans_eq (by ring))).impl fun s s' x =>
      ⟨x.1, (norm_le_of_coord (r := δ / 2) fun c => by simpa using (x.2 () c).le).trans_eq (by ring)⟩

theorem floor (X : Ω → Arr a) (d : 0 < δ) (l : ∀ s s', R s s' → ‖X s - X s'‖ ≤ B * δ) :
    Tell a B (n + 1) k fun s s' => R s s' ∧ intPart (δ⁻¹ • X s) = intPart (δ⁻¹ • X s') :=
  h.succ <| (h.2.floor (I := Unit) (fun s _ => coord (δ⁻¹ • X s)) (by linarith [h.1]) fun s s' r _ c => by
    grw [coord_sub_le, ← smul_sub, norm_smul, l s s' r, norm_inv, Real.norm_of_nonneg d.le, mul_comm B, inv_mul_cancel_left₀ d.ne']
    linarith [h.1]).impl fun s s' x => ⟨x.1, funext (x.2 ())⟩

theorem unwrap {N : ℕ} (p : 0 < N) (X : Ω → Coord a → ℤ) (l : ∀ s s', R s s' → ∀ c, (X s c : ZMod N) = X s' c ∧ |(X s c : ℝ) - X s' c| ≤ B * N) :
    Tell a B (n + 1) k fun s s' => R s s' ∧ X s = X s' :=
  h.succ <| (h.2.shrink (I := Unit) (δ := N) (fun s _ c => X s c) (by linarith [h.1]) (by positivity) fun s s' r _ c =>
    (l s s' r c).2.trans (by gcongr; linarith [h.1])).impl fun s s' x => ⟨x.1, funext fun c => sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd
      ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (l s s' x.1 c).1.symm) (by exact_mod_cast x.2 () c))⟩

theorem lattice (X : Ω → Arr a) : Tell a B (n + 1) k fun s s' => R s s' ∧
    ∀ l ∈ lattice a, ‖X s - X s' - l‖ ≤ 1 / 2 → whole (X s) - whole (X s') = l :=
  (h.shrink (fun s => whole (X s) - X s) (δ := 1 / 4) (by norm_num) fun s s' _ => by
    rw [sub_sub_sub_comm]; linarith [norm_whole_sub (X s) (X s'), h.1]).impl fun s s' x => ⟨x.1, fun l m e =>
      sub_eq_zero.1 (eq_zero_of_mem (sub_mem (sub_mem (whole_mem _) (whole_mem _)) m) (by
        rw [sub_sub_sub_comm] at x
        linarith [norm_sub_le_norm_sub_add_norm_sub (whole (X s) - whole (X s')) (X s - X s') l, x.2]))⟩

variable [NeZero E] (f : Ω → Reg a E)

omit h in
theorem _root_.FiniteCoverTheory.Generic.Tests.val_eq (x : Reg a E) (c) : ((x () c).val : ℝ) = E ^ 2 * coord (x.vec ()) c := by
  simp only [DigitLevelRegister.vec, map_smul, Pi.smul_apply, Vec.coord_array_eq_val, smul_eq_mul]; rw [mul_inv_cancel_left₀ (by simp [NeZero.ne])]

theorem eq (l : ∀ s s', R s s' → ‖(f s).vec () - (f s').vec ()‖ ≤ B / E ^ 2) : Tell a B (n + 1) k fun s s' => R s s' ∧ f s = f s' :=
  h.succ <| (h.2.int (I := Unit) (fun s _ c => (f s () c).val) (by linarith [h.1]) fun s s' r _ c => by
    simp only [Int.cast_natCast, val_eq]
    grw [← mul_sub, abs_mul, abs_sq, coord_sub_le, l s s' r, mul_div_cancel₀ _ (by simp [NeZero.ne])]; linarith [h.1]).impl
      fun s s' x => ⟨x.1, funext₂ fun i c => ZMod.val_injective _ (Int.ofNat_inj.1 congr($(x.2) i c))⟩

theorem plus (V : Ω → Arr a) (l : ∀ s s', R s s' → ‖V s - V s'‖ ≤ 10 * E) : Tell a B (n + 1) k fun s s' => R s s' ∧
    ‖(plus (f s) (V s)).vec () - (plus (f s') (V s')).vec () - ((f s).vec () - (f s').vec ()) - (V s - V s')‖ ≤ 2 / E ^ 2 := by
  have E1 : (1 : ℝ) ≤ E := by exact_mod_cast NeZero.pos E
  let Y (s) := (Tests.plus (f s) (V s)).vec () - (f s).vec () - V s
  let X (s c) : ℤ := (Tests.plus (f s) (V s) () c).val - (f s () c).val - intPart (((E : ℝ) ^ 2) • V s) c
  have e (s s' c) : |(X s c : ℝ) - X s' c - E ^ 2 * coord (Y s - Y s') c| ≤ 1 := by
    simp only [X, Y, intPart, Int.cast_sub, Int.cast_natCast, val_eq, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [abs_le]; constructor <;> linarith [Int.floor_le (E ^ 2 * coord (V s) c), Int.lt_floor_add_one (E ^ 2 * coord (V s) c),
      Int.floor_le (E ^ 2 * coord (V s') c), Int.lt_floor_add_one (E ^ 2 * coord (V s') c)]
  have y (s s') : Y s - Y s' =
    (Tests.plus (f s) (V s)).vec () - (Tests.plus (f s') (V s')).vec () - ((f s).vec () - (f s').vec ()) - (V s - V s') := by simp only [Y]; abel
  refine (h.unwrap (NeZero.pos (E ^ 3)) X fun s s' r c => ⟨by simp [X, Tests.plus], ?_⟩).impl fun s s' x => ⟨x.1, ?_⟩
  · grw [sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub _ _).trans (e s s' c)), abs_mul, abs_sq, abs_coord_le, y, norm_sub_le, l s s' r, norm_sub_le,
      norm_sub_le_of_le (DigitLevelRegister.norm_le ..) (DigitLevelRegister.norm_le ..), norm_sub_le_of_le (DigitLevelRegister.norm_le ..) (DigitLevelRegister.norm_le ..), ← h.1]
    push_cast; nlinarith [one_le_pow₀ E1 (n := 3)]
  · refine y s s' ▸ (norm_le_of_coord (r := 1 / E ^ 2) fun c => ?_).trans_eq (by ring)
    have := e s s' c
    rwa [x.2, sub_self, zero_sub, abs_neg, abs_mul, abs_sq, ← le_div_iff₀' (by positivity)] at this

end Tell
end FiniteCoverTheory.Generic.Tests
