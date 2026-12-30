import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedTests.Carries

noncomputable section
namespace FiniteCoverTheory.Generic.Tests
open Entropy Real Cost Cost.Tests

variable {a n E : ℕ} {Ω α β : Type} [Fintype Ω] {B W u u' : ℝ} {R : Ω → Ω → Prop} {A A' Δ x y : Arr a} {ρ : ℂ}

def Steps (A : Arr a) (W u : ℝ) (Δ : Arr a) : Prop := ∃ l ∈ lattice a, ‖l‖ ≤ 6 * W ∧ ‖Δ - A * l‖ ≤ u

theorem Steps.change (h : Steps A W u Δ) (e : u + ‖A - A'‖ * (6 * W) ≤ u') : Steps A' W u' Δ :=
  h.imp fun l k => ⟨k.1, k.2.1, by
    grw [norm_sub_le_norm_sub_add_norm_sub _ (A * l), k.2.2, ← sub_mul, norm_mul_le, k.2.1, e]⟩

def coset (A : Arr a) (W u : ℝ) (x : Arr a) := (intPart (u⁻¹ • (x - A * whole (A⁻¹ * x))), intPart (W⁻¹ • (A⁻¹ * x)))

theorem of_coset_eq (w : 1 ≤ W) (p : 0 < u) (h : coset A W u x = coset A W u y) :
    ‖whole (A⁻¹ * x) - whole (A⁻¹ * y)‖ ≤ 6 * W ∧ ‖x - y - A * (whole (A⁻¹ * x) - whole (A⁻¹ * y))‖ ≤ 2 * u := by
  constructor
  · grw [norm_le_insert' _ (A⁻¹ * x - A⁻¹ * y), norm_whole_sub, norm_le_of_intPart (by linarith) congr($h.2)]; linarith
  · rw [mul_sub, sub_sub_sub_comm]; exact norm_le_of_intPart p congr($h.1)

structure Roomy (E W : ℝ) (A : Arr a) : Prop where
  one_le : 1 ≤ W
  big : 400 ≤ E
  ge (k) : E⁻¹ ≤ ‖A k‖
  le : ‖A‖ * W ≤ E

namespace Roomy
variable {E : ℝ} (h : Roomy E W A)
include h

theorem pos : 0 < E := by linarith [h.big]
theorem ne (k) : A k ≠ 0 := norm_pos_iff.1 ((inv_pos.2 h.pos).trans_le (h.ge k))
theorem inv_mul : A⁻¹ * A = 1 := funext fun k => inv_mul_cancel₀ (h.ne k)

theorem norm_inv : ‖A⁻¹‖ ≤ E := (pi_norm_le_iff_of_nonneg h.pos.le).2 fun k => by
  rw [Pi.inv_apply, _root_.norm_inv]; exact inv_le_of_inv_le₀ h.pos (h.ge k)

theorem undo {l : Arr a} (e : ‖x - y - A * l‖ ≤ 100 / E ^ 2) : ‖A⁻¹ * x - A⁻¹ * y - l‖ ≤ 1 / 2 := by
  have := norm_mul_le_of h.norm_inv e
  rw [mul_sub, mul_sub, ← mul_assoc, h.inv_mul, one_mul] at this
  have p := h.pos
  exact this.trans (by field_simp; linarith [h.big])

theorem tell {k : Ω → α} (t : Tell a B n k R) (X : Ω → Arr a) (m : ∀ s s', R s s' → Steps A W (100 / E ^ 2) (X s - X s')) :
    Tell a B (n + 3) k fun s s' => R s s' ∧ coset A W (E ^ 2)⁻¹ (X s) = coset A W (E ^ 2)⁻¹ (X s') := by
  have p := h.pos; have w := h.one_le; have b := t.big
  have t := (t.lattice (A⁻¹ * X ·)).floor (fun s => X s - A * whole (A⁻¹ * X s)) (δ := (E ^ 2)⁻¹) (by positivity) fun s s' x => by
    obtain ⟨l, mem, -, e⟩ := m s s' x.1
    rw [sub_sub_sub_comm, ← mul_sub, x.2 l mem (h.undo e)]; exact e.trans (by rw [div_eq_mul_inv]; gcongr)
  refine (t.floor (A⁻¹ * X ·) (δ := W) (by linarith) fun s s' x => ?_).impl fun s s' x => ⟨x.1.1.1, Prod.ext x.1.2 x.2⟩
  obtain ⟨l, -, le, e⟩ := m s s' x.1.1
  grw [norm_le_insert' _ l, h.undo e, le]; nlinarith

end Roomy

variable [NeZero E]

theorem logb_card_reg : logb 2 (Fintype.card (Reg a E)) = Fintype.card (Coord a) * logb 2 (E ^ 3) := by
  rw [logb_card_rung_eq, Fintype.card_unit, Nat.cast_one, one_mul]

theorem Roomy.ent_le (h : Roomy E W A) : ent (fun s : Reg a E => coset A W (E ^ 2)⁻¹ (s.vec ())) ≤ Fintype.card (Coord a) * logb 2 (49 * E ^ 3 / W) := by
  have p := h.pos; have w := h.one_le
  have key (X : Reg a E → Arr a) (c : Coord a) {r : ℝ} (o : 1 ≤ r) (l : ∀ s, ‖X s c.1‖ ≤ 2 * r) : ent (fun s => intPart (X s) c) ≤ logb 2 (7 * r) := by
    refine (ent_le_of_abs_le (N := 3 * r) (by linarith) fun s => ?_).trans (logb_le_logb_of_le one_lt_two (by linarith) (by linarith))
    have a := abs_floor_sub_floor (coord (X s) c) 0
    have b : |coord (X s) c| ≤ ‖X s c.1‖ := by obtain ⟨k, _ | _⟩ := c <;> simp [Complex.abs_re_le_norm, Complex.abs_im_le_norm]
    simp only [Int.floor_zero, Int.cast_zero, sub_zero] at a
    rw [intPart]; linarith [l s]
  refine (ent_pair_le ..).trans ((add_le_add (ent_pi_le _) (ent_pi_le _)).trans ?_)
  rw [← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun c _ => ?_
  have ge := h.ge c.1; have q := norm_pos_iff.2 (h.ne c.1)
  have le : ‖A c.1‖ * W ≤ E := by grw [norm_le_pi_norm, h.le]
  refine (add_le_add (key _ c (r := E ^ 2 * ‖A c.1‖) ?_ fun s => ?_) (key _ c (r := E / (‖A c.1‖ * W)) ?_ fun s => ?_)).trans_eq ?_
  · grw [← ge]; field_simp; linarith [h.big]
  · have := (norm_le_pi_norm _ c.1).trans (norm_sub_intPart (A⁻¹ * s.vec ()))
    rw [show s.vec () - A * whole (A⁻¹ * s.vec ()) = A * (A⁻¹ * s.vec () - whole (A⁻¹ * s.vec ())) by
      rw [mul_sub, ← mul_assoc, mul_comm A A⁻¹, h.inv_mul, one_mul]]
    grw [Pi.smul_apply, Pi.mul_apply, norm_smul, norm_mul, whole, this]; exact le_of_eq (by simp; ring)
  · rwa [one_le_div (by positivity)]
  · grw [Pi.smul_apply, Pi.mul_apply, norm_smul, norm_mul, norm_le_pi_norm (s.vec ()), DigitLevelRegister.norm_le]
    exact le_of_eq (by simp [abs_of_pos (by linarith : 0 < W)]; field_simp)
  · rw [← logb_mul (by positivity) (by positivity)]; congr 1; field_simp; norm_num

structure IsBox (W : ℝ) (ρ : ℂ) (k : Reg a E → β) : Prop where
  steps {s s'} : k s = k s' → Steps (monom ρ) W (3 / E ^ 2) (s.vec () - s'.vec ())
  le : ‖(monom ρ : Arr a)‖ * W ≤ E
  tell {Ω α : Type} [Fintype Ω] {k' : Ω → α} {B n R} (f : Ω → Reg a E) : Tell a B n k' R →
    (∀ s s', R s s' → Steps (monom ρ) W (3 / E ^ 2) ((f s).vec () - (f s').vec ())) → Tell a B (n + 3) k' fun s s' => R s s' ∧ k (f s) = k (f s')
  forgets : |given id k - Fintype.card (Coord a) * logb 2 W| ≤ 2 * cr a 100

theorem Roomy.forgets (h : Roomy E W A) :
    |given id (fun s : Reg a E => coset A W (E ^ 2)⁻¹ (s.vec ())) - Fintype.card (Coord a) * logb 2 W| ≤ 2 * cr a 100 := by
  have p := h.pos; have w := h.one_le
  have c0 := cr_nonneg_of_nonneg (a := a) (B := 100) (by norm_num)
  have c : Fintype.card (Coord a) * logb 2 49 ≤ cr a 100 := by rw [cr_eq_card_mul_logb]; gcongr <;> norm_num
  rw [abs_le]; constructor
  · have := h.ent_le
    rw [logb_div (by positivity) (by positivity), logb_mul (by simp) (by positivity)] at this
    rw [given_id, logb_card_reg]; linarith
  have box {s s' : Reg a E} := of_coset_eq (A := A) (x := s.vec ()) (y := s'.vec ()) w (by positivity : 0 < ((E : ℝ) ^ 2)⁻¹)
  have n := (Near.refl fun s : Reg a E => coset A W (E ^ 2)⁻¹ (s.vec ())).int (I := Unit) (B := 6 * W) (fun s _ => intPart (A⁻¹ * s.vec ()))
    (by positivity) fun s s' x _ c => by simpa [whole] using (coord_sub_le _ _ c).trans (box x).1
  have t := ((Tell.refl (a := a) le_rfl fun s : Reg a E => (intPart (A⁻¹ * s.vec ()), coset A W (E ^ 2)⁻¹ (s.vec ()))).eq id fun s s' x => by
    have := (box (congrArg Prod.snd x)).2
    rw [whole, show intPart (A⁻¹ * s.vec ()) = _ from congrArg Prod.fst x] at this
    simp only [whole, sub_self, mul_zero, sub_zero] at this
    exact this.trans (by rw [div_eq_mul_inv]; gcongr; norm_num)).given_le (m := 1) (k' := id) fun _ _ x => x.2
  have n := (given_triangle ..).trans (add_le_add t (n.given_le fun s s' x => Prod.ext (congrFun x.2 ()) x.1))
  have : carry Unit (Coord a) (6 * W) ≤ Fintype.card (Coord a) * logb 2 (49 * W) := by
    simp only [carry, Fintype.card_unit, Nat.cast_one, one_mul]; gcongr; simp; linarith
  rw [logb_mul (by simp) (by positivity)] at this
  push_cast at n; linarith

structure Wide (a : ℕ) (E W : ℝ) (ρ : ℂ) : Prop where
  one_le : 1 ≤ W
  ne : ρ ≠ 0
  le : 400 * (‖(monom ρ : Arr a)‖ * W) ≤ E
  inv : 2 * ‖(monom ρ⁻¹ : Arr a)‖ ≤ E

theorem one_le_norm_monom (ρ : ℂ) : 1 ≤ ‖(monom ρ : Arr a)‖ := by simpa using norm_le_pi_norm (monom ρ : Arr a) 0

theorem rounds_self {E : ℝ} (p : 0 ≤ E) (ρ : ℂ) : Rounds E (monom ρ : Arr a) ρ := by rw [Rounds, sub_self, norm_zero]; positivity

theorem Wide.big {E : ℝ} (h : Wide a E W ρ) : 400 * W ≤ E := by nlinarith [h.le, h.one_le, one_le_norm_monom (a := a) ρ]

theorem Wide.roomy {E : ℝ} (h : Wide a E W ρ) (r : Rounds E A ρ) : Roomy E W A := by
  have w := h.one_le; have b := h.big
  have p : 0 < E := by linarith
  have r : ‖A - monom ρ‖ ≤ E⁻¹ := le_trans r (inv_anti₀ p (by nlinarith [mul_pos p p]))
  refine ⟨w, by linarith, fun k => ?_, ?_⟩
  · have e := congr(‖$(monom_inv_mul (a := a) h.ne) k‖)
    rw [Pi.mul_apply, norm_mul, Pi.one_apply, norm_one] at e
    have : 2 * E⁻¹ ≤ ‖monom ρ k‖ := by
      rw [mul_inv_le_iff₀ p]; nlinarith [h.inv, norm_le_pi_norm (monom ρ⁻¹ : Arr a) k, norm_nonneg (monom ρ k)]
    have r : ‖A k - monom ρ k‖ ≤ _ := (norm_le_pi_norm (A - monom ρ) k).trans r
    linarith [norm_le_insert (A k) (monom ρ k)]
  · grw [norm_le_insert' A (monom ρ), r, inv_le_one_of_one_le₀ (by linarith)]; linarith [h.le]

theorem Wide.isBox (h : Wide a E W ρ) (r : Rounds E A ρ) : IsBox W ρ fun s : Reg a E => coset A W (E ^ 2)⁻¹ (s.vec ()) := by
  have k := h.roomy r; have p := k.pos; have w := h.one_le
  have e : ‖A - monom ρ‖ * (6 * W) ≤ ((E : ℝ) ^ 2)⁻¹ := by rw [Rounds] at r; grw [r]; field_simp; linarith [h.big]
  refine ⟨fun x => Steps.change ⟨_, sub_mem (whole_mem _) (whole_mem _), of_coset_eq w (by positivity) x⟩ (by rw [div_eq_mul_inv]; linarith),
    by linarith [h.le], fun f t m => k.tell t _ fun s s' x => (m s s' x).change ?_, k.forgets⟩
  rw [norm_sub_rev, div_eq_mul_inv, div_eq_mul_inv]; linarith [(by positivity : 0 < ((E : ℝ) ^ 2)⁻¹)]

theorem IsBox.gap_le {g : GaussianInt} {k : Reg a E → α} {k' : Reg a E → β} (h : IsBox W g k) (h' : IsBox W 1 k') (w : 1 ≤ W) (b : 100 ≤ B)
    (l : 9 * ‖(monom g : Arr a)‖ ≤ B) : gap k k' ≤ 8 * cr a B + 4 * cr a 100 := by
  have e : 3 / (E : ℝ) ^ 2 ≤ 3 := div_le_self (by simp) (by exact_mod_cast NeZero.pos (E ^ 2))
  have t := (Tell.refl (a := a) b k).shrink (·.vec ()) (δ := W) (by linarith) fun s s' x => by
    obtain ⟨z, -, le, near⟩ := h.steps x
    grw [norm_le_insert' _ (monom g * z), near, norm_mul_le, le, e]; nlinarith [one_le_norm_monom (a := a) g]
  have t := (h'.tell id t fun s s' x => by
    obtain ⟨z, m, -, near⟩ := h.steps x.1
    refine ⟨_, mul_mem (monom_mem g) m, ?_, by simpa using near⟩
    grw [norm_le_insert (s.vec () - s'.vec ()), near, x.2, e]; linarith).given_le (m := 4) (k' := k') fun _ _ x => x.2
  have f := abs_le.1 h.forgets; have f' := abs_le.1 h'.forgets
  rw [given_id] at f f'; push_cast at t
  rw [gap, given_swap k k']; linarith [f.1, f'.2]

end FiniteCoverTheory.Generic.Tests
