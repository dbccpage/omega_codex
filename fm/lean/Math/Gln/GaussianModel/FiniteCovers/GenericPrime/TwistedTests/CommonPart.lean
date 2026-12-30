import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedTests.NegativeBoxes
import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.WordDoubling

noncomputable section
namespace FiniteCoverTheory.Generic.Tests
open Entropy Real Cost Cost.Tests
open scoped ComplexConjugate

variable {a E E₀ W q m n : ℕ} {X α β κ : Type} {ζ : ℂ} {g : GaussianInt} {K Q u : ℝ} {d₀ d : Fin W → Unit → Coord a → ℤ}

def corner : Coord a := ((.last a, .last a), false)

theorem coord_corner (ζ : ℂ) (x : Arr a) : coord (monom ζ * x) corner = Complex.normSq ζ ^ a * coord x corner := by
  rw [corner, coord_false, coord_false, Pi.mul_apply, monom, ← mul_pow, Complex.mul_conj, ← Complex.ofReal_pow, Complex.re_ofReal_mul]; rfl

theorem normSq_pow_le (ζ : ℂ) : Complex.normSq ζ ^ a ≤ ‖(monom ζ : Arr a)‖ := by
  have := (le_abs_self _).trans (abs_coord_le (monom ζ * 1 : Arr a) corner)
  rw [coord_corner] at this; simpa [corner] using this

theorem norm_monom_inv (h : 1 ≤ ‖ζ‖) : ‖(monom ζ⁻¹ : Arr a)‖ ≤ 1 := by
  simpa using norm_monom_le (a := a) ((norm_inv ζ).trans_le (inv_le_one_of_one_le₀ h)) le_rfl

theorem one_le_norm (h : (g : ℂ) ≠ 0) : 1 ≤ ‖(g : ℂ)‖ := by
  rw [← one_le_sq_iff₀ (norm_nonneg _), Complex.sq_norm, ← GaussianInt.intCast_real_norm]
  exact_mod_cast GaussianInt.norm_pos.2 (by simpa using h)

theorem common {Δ l : Arr a} {j : ℤ} (ne : ζ ≠ 0) (g0 : (g : ℂ) ≠ 0) (norm : Complex.normSq g = q) (mem : l ∈ lattice a)
    (near : ‖Δ + (j : ℝ) • monom ζ⁻¹ - monom (ζ⁻¹ * g) * l‖ ≤ u) (small : ‖(monom ζ : Arr a)‖ * u ≤ 1 / 4)
    (h : ‖monom (g : ℂ)⁻¹ * (monom ζ * Δ)‖ ≤ 1 / 4) (k : |coord (monom ζ * Δ) corner| ≤ 1 / 4) : (q ^ a : ℤ) ∣ j ∧ ‖Δ‖ ≤ u := by
  have e : ‖monom ζ * Δ - (monom g * l - (j : ℝ) • 1)‖ ≤ 1 / 4 := by
    refine le_of_eq_of_le ?_ ((norm_mul_le_of le_rfl near).trans small)
    rw [mul_sub, mul_add, mul_smul_comm, monom_mul_inv ne, ← mul_assoc, ← monom_mul, mul_inv_cancel_left₀ ne]; congr 1; abel
  obtain ⟨z, rfl⟩ := mem_lattice.1 mem
  have dvd : j = q ^ a * z corner := sub_eq_zero.1 (Int.abs_lt_one_iff.1 ((Int.cast_lt (R := ℝ)).1 (by
    have := (coord_sub_le _ _ corner).trans e
    rw [map_sub, Pi.sub_apply, coord_corner g, norm, coord_ofInt, show coord ((j : ℝ) • 1 : Arr a) corner = j by simp [corner]] at this
    push_cast; rw [abs_lt]; constructor <;> linarith [abs_le.1 this, abs_le.1 k])))
  let w : Arr a := z corner • fun k => monom (g : ℂ) (k.1.rev, k.2.rev)
  have mul : monom g * w = (j : ℝ) • 1 := funext fun k => by
    have : (q : ℂ) = g * conj (g : ℂ) := by rw [Complex.mul_conj, norm]; rfl
    calc _ = z corner * (((g : ℂ) ^ (k.1.rev : ℕ) * g ^ k.1.1) * (conj (g : ℂ) ^ (k.2.rev : ℕ) * conj (g : ℂ) ^ k.2.1)) := by
          simp only [w, monom, Pi.mul_apply, Pi.smul_apply, zsmul_eq_mul, Pi.intCast_apply]; ring
      _ = _ := by simp [← pow_add, Nat.add_sub_cancel' (Fin.is_le _), dvd, this, mul_pow, mul_comm]
  have : ofInt z = w := sub_eq_zero.1 (eq_zero_of_mem (sub_mem mem (zsmul_mem (mem_lattice_iff.2 fun _ => mem_lattice_iff.1 (monom_mem g) _) _)) (by
    have := norm_mul_le_of (norm_monom_inv (one_le_norm g0)) e
    rw [← mul, ← mul_sub, mul_sub, ← mul_assoc _ (monom g), monom_inv_mul g0, one_mul] at this
    linarith [norm_le_insert (monom (g : ℂ)⁻¹ * (monom ζ * Δ)) (ofInt z - w)]))
  exact ⟨⟨_, dvd⟩, by rwa [this, monom_mul, mul_assoc, mul, mul_smul_one, add_sub_cancel_right] at near⟩

abbrev word (s : Fin W) (_ : Unit) : ℕ := s

abbrev Core (X : Type) (a W E E₀ : ℕ) := ((Fin W × Reg a E) × X) × Reg a E₀

def diff (s : Core X a W E E₀) : Arr a := s.1.1.2.vec () - s.2.vec ()

def linkWord (Q : ℝ) (m : ℕ) (s : Core X a W E E₀) : Vec a W × ZMod m := (.of (intPart (monom (Q : ℂ)⁻¹ * diff s)), intPart (diff s) corner)

def linkVar (s : Core X a W E E₀) := intPart ((E₀ : ℝ)⁻¹⁻¹ • diff s)

def topGoal (d : Fin W → Unit → Coord a → ℤ) (m : ℕ) (hi : X → κ) (s : (Fin W × Reg a E) × X) := (goal d s.1, s.1.1.1 % m, hi s.2)

def twinGoal (d₀ d : Fin W → Unit → Coord a → ℤ) (m : ℕ) (hi : X → κ) (s : Core X a W E E₀) := (goal d₀ (s.1.1.1, s.2), topGoal d m hi s.1)

structure IsShiftPair (ζ : ℂ) (K : ℝ) (E E₀ : ℕ) (d₀ d : Fin W → Unit → Coord a → ℤ) : Prop where
  mild : Mild a ζ K
  pos : 0 < W
  low : W ≤ E₀
  le : E₀ ≤ E
  big : K ≤ E
  shift₀ : IsShift ζ E₀ word d₀
  shift : IsShift ζ E word d

namespace IsShiftPair
variable (h : IsShiftPair ζ K E E₀ d₀ d)
include h

theorem up : W ≤ E := h.low.trans h.le

theorem sq : 100 ≤ K ^ 2 ∧ 50 * K ≤ K ^ 2 := by constructor <;> nlinarith [h.mild.ge]

theorem mild' : Mild a ζ (2 * K ^ 2) := ⟨h.mild.ne, by linarith [h.mild.le, h.sq], by linarith [h.mild.inv, h.sq]⟩

theorem err_le {s s' : Core X a W E E₀} (e : linkVar s = linkVar s') (l : ‖err (monom ζ) (s.2.vec () - s'.2.vec ())‖ ≤ 3 / E₀) :
    ‖err (monom ζ) (s.1.1.2.vec () - s'.1.1.2.vec ())‖ ≤ K / E₀ := by
  have p := h.pos.trans_le h.low
  rw [show s.1.1.2.vec () - s'.1.1.2.vec () = diff s - diff s' + (s.2.vec () - s'.2.vec ()) by simp only [diff]; abel, map_add]
  grw [norm_add_le, l, norm_err_le, norm_le_of_intPart (by positivity) e, h.mild.le]; field_simp; linarith [h.mild.ge]

variable [NeZero E] [NeZero E₀] [Fintype X]

theorem tell_diff {k : Core X a W E E₀ → α} (e : ∀ s s', k s = k s' → goal d₀ (s.1.1.1, s.2) = goal d₀ (s'.1.1.1, s'.2)) :
    Tell a (K ^ 2) 1 k fun s s' => k s = k s' ∧ ‖diff s - diff s' - (offset ζ word s.1.1 () - offset ζ word s'.1.1 ())‖ ≤ 8 / E₀ := by
  have t := Tell.refl (a := a) h.sq.1 k
  refine (t.succ (h.shift₀.near_offset h.mild' (fun s _ => s.2.trans_le h.low) _ t.2 e)).impl fun s s' x => ⟨x.1, ?_⟩
  refine le_of_eq_of_le ?_ ((x.2 ()).trans (div_le_div_of_nonneg_left (by simp) (by simpa using NeZero.pos E₀) ?_))
  · rw [← norm_neg]; simp only [diff, offset]; congr 1; abel
  · exact_mod_cast Nat.le_self_pow two_ne_zero _

theorem given_forced {Q v r} (k : IsError (E := E) Q (DigitLevelRegister.vec (I := Unit) (a := a) (E := E)) ζ v r) (m) (hi : X → κ) :
    given (fun s : Core X a W E E₀ => (linkVar s, v s.1.1.2)) (twinGoal d₀ d m hi) ≤ 4 * cr a (K ^ 2) := by
  have K0 := h.mild.ge; have p := NeZero.pos E₀; have := NeZero.pos E
  have t := h.tell_diff (k := twinGoal d₀ d m hi) fun _ _ e => congr($e.1)
  have t := t.succ (h.shift.near_offset h.mild' (fun s _ => s.2.trans_le h.up) (·.1.1) t.2 fun _ _ e => congrArg (·.2.1) e.1)
  have t := t.floor diff (δ := (E₀ : ℝ)⁻¹) (by positivity) fun s s' x => by
    have : (E₀ : ℝ) ≤ E ^ 2 := by exact_mod_cast h.le.trans (Nat.le_self_pow two_ne_zero _)
    grw [norm_le_insert' _ (offset ζ word s.1.1 () - offset ζ word s'.1.1 ()), x.1.2, x.2, ← this]; field_simp; linarith [h.sq.1]
  have t := t.succ (t.2.int (fun s => v s.1.1.2) (by positivity) fun s s' x i c => (k.ge (by
    rw [vec_sub_vec ζ word s.1.1 s'.1.1, map_add, map_smul, err_monom_inv h.mild.ne, smul_zero, add_zero]
    grw [norm_err_le, x.1.2 i, h.mild.le]; field_simp; linarith [h.big]) c).trans (by linarith [h.sq.1]))
  exact t.given_le (m := 4) fun s s' x => Prod.ext x.1.2 x.2

variable {k : Reg a E → β} (box : IsBox W (ζ⁻¹ * g) k) (size : Mild a (g / Q) K) (norm : Complex.normSq g = q) (one : 1 ≤ Q) (pow : (Q ^ 2) ^ a = m)
include box size norm one pow

set_option maxHeartbeats 400000 in
theorem le_join (hi : X → κ) : given (twinGoal d₀ d (q ^ a) hi)
    (fun s : Core X a W E E₀ => (linkWord Q m s, goal d₀ (s.1.1.1, s.2), k s.1.1.2, hi s.1.2)) ≤ 6 * cr a (K ^ 2) := by
  have K0 := h.mild.ge; have big := h.big; have ⟨K1, K2⟩ := h.sq
  have W1 : (1 : ℝ) ≤ W := by exact_mod_cast h.pos
  have m1 : (1 : ℝ) ≤ m := pow ▸ one_le_pow₀ (one_le_pow₀ one)
  have w : 8 / (E₀ : ℝ) ≤ 8 := div_le_self (by simp) (by exact_mod_cast NeZero.pos E₀)
  have e : K / 50 * (3 / E ^ 2) ≤ 1 / 4 := by grw [← big]; field_simp; linarith
  have Q1 : ‖(monom (Q : ℂ)⁻¹ : Arr a)‖ ≤ 1 := norm_monom_inv (by simpa using one.trans (le_abs_self _))
  have ⟨g0, Q0⟩ := div_ne_zero_iff.1 size.ne
  let O (s : Core X a W E E₀) := offset ζ word s.1.1 ()
  have t : Tell a _ _ _ fun s s' => _ ∧ ‖diff s - diff s' - (O s - O s')‖ ≤ _ :=
    h.tell_diff (k := fun s : Core X a W E E₀ => (linkWord Q m s, goal d₀ (s.1.1.1, s.2), k s.1.1.2, hi s.1.2)) fun _ _ e => congr($e.2.1)
  have t := t.unwrap h.pos (fun s => intPart (monom (Q : ℂ)⁻¹ * diff s)) fun s s' x c => ⟨congrArg (·.1.1 c) x.1, by
    obtain ⟨l, -, le, near⟩ := box.steps (congrArg (·.2.2.1) x.1)
    have : monom (Q : ℂ)⁻¹ * diff s - monom (Q : ℂ)⁻¹ * diff s' = monom ζ⁻¹ * monom (g / Q) * l + monom (Q : ℂ)⁻¹ * (diff s - diff s' - (O s - O s') +
        (s.1.1.2.vec () - s'.1.1.2.vec () - monom (ζ⁻¹ * g) * l) - ((word s.1.1.1 () : ℝ) - word s'.1.1.1 ()) • monom ζ⁻¹) := by
      simp only [O, offset, sub_smul, div_eq_mul_inv, monom_mul]; ring
    have := this ▸ norm_add_le_of_le (norm_mul_le_of (norm_mul_le_of h.mild.inv size.le) le) (norm_mul_le_of Q1 (norm_sub_le_of_le (norm_add_le_of_le x.2 near)
      ((norm_smul_le ..).trans (mul_le_mul (abs_word_sub (u := word) (fun s _ => s.2) s.1.1.1 s'.1.1.1 ()) h.mild.inv (norm_nonneg _) W.cast_nonneg))))
    simp only [intPart]; grw [abs_floor_sub_floor, coord_sub_le, this]
    nlinarith [mul_le_mul_of_nonneg_right K2 W.cast_nonneg, mul_le_mul_of_nonneg_right K1 W.cast_nonneg]⟩
  have t := t.impl (R' := fun s s' => (_ ∧ ‖diff s - diff s' - (O s - O s')‖ ≤ 8) ∧ ‖monom (Q : ℂ)⁻¹ * (diff s - diff s')‖ ≤ 2 * 1) fun s s' x =>
    ⟨⟨x.1.1, x.1.2.trans w⟩, mul_sub _ (diff s) _ ▸ norm_le_of_intPart one_pos (by simpa using x.2)⟩
  have t := t.unwrap (N := m) (by exact_mod_cast m1) (fun s _ => intPart (diff s) corner) fun s s' x c => ⟨congrArg (·.1.2) x.1.1, by
    have := (abs_coord_le _ corner).trans x.2
    rw [coord_corner, map_inv₀, Complex.normSq_ofReal, ← _root_.sq, inv_pow, pow, abs_mul, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ (by linarith), map_sub,
      Pi.sub_apply] at this
    simp only [intPart]; grw [abs_floor_sub_floor, this]; nlinarith⟩
  have t := t.shrink (fun s => monom (g : ℂ)⁻¹ * (monom ζ * O s)) (δ := 1 / 4) (by norm_num) fun s s' x => by
    have := norm_mul_le_of (norm_mul_le_of size.inv h.mild.le) (norm_sub_le_of_le x.1.2 (norm_mul_le_of Q1 x.1.1.2))
    refine le_of_eq_of_le (congrArg _ ?_) (this.trans (by nlinarith))
    rw [show (g : ℂ)⁻¹ = (g / Q : ℂ)⁻¹ * (Q : ℂ)⁻¹ by field_simp, monom_mul]; ring
  have t := t.shrink (fun s => coord (monom ζ * O s) corner • 1) (δ := 1 / 4) (by norm_num) fun s s' x => by
    have b := (coord_sub_le _ _ corner).trans x.1.1.1.2
    have c := (Int.abs_sub_lt_one_of_floor_eq_floor (congrFun x.1.2 corner)).le
    simp only [map_sub, Pi.sub_apply] at b
    have : |coord (O s) corner - coord (O s') corner| ≤ 9 := by rw [abs_le] at *; constructor <;> linarith [b.1, b.2, c.1, c.2]
    grw [← sub_smul, norm_smul, norm_one, coord_corner, coord_corner, ← mul_sub, norm_mul, Real.norm_of_nonneg (pow_nonneg (Complex.normSq_nonneg _) _),
      normSq_pow_le, h.mild.le, Real.norm_eq_abs, this]
    linarith
  have t := t.impl (R' := fun s s' => (goal d₀ (s.1.1.1, s.2) = goal d₀ (s'.1.1.1, s'.2) ∧ hi s.1.2 = hi s'.1.2) ∧
      (q ^ a : ℤ) ∣ s.1.1.1.1 - s'.1.1.1.1 ∧ ‖O s - O s'‖ ≤ 3 / E ^ 2) (by
    intro s s' r
    have x := r.1.1.1.1.1; have b := r.1.2; have c := r.2
    obtain ⟨l, mem, -, near⟩ := box.steps (congrArg (·.2.2.1) x)
    rw [vec_sub_vec ζ word s.1.1 s'.1.1] at near
    rw [← mul_sub, ← mul_sub] at b
    rw [← sub_smul, norm_smul, norm_one, mul_one, Real.norm_eq_abs, ← Pi.sub_apply, ← map_sub, ← mul_sub] at c
    have := common (j := s.1.1.1.1 - s'.1.1.1.1) (u := 3 / E ^ 2) (Δ := O s - O s') h.mild.ne g0 norm mem
      (by simpa only [Int.cast_sub, Int.cast_natCast, O, word] using near) (by grw [h.mild.le, e]) b c
    have x := (Prod.mk.inj (Prod.mk.inj x).2)
    exact ⟨⟨x.1, (Prod.mk.inj x.2).2⟩, this⟩)
  have t := t.succ (h.shift.near_goal (B := 2 * K ^ 2) (fun s : Core X a W E E₀ => s.1.1) t.2 (by linarith) fun s s' x _ =>
    x.2.2.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)))
  refine t.given_le (m := 6) fun s s' x => ?_
  have : s.1.1.1.1 % q ^ a = s'.1.1.1.1 % q ^ a := (Nat.modEq_iff_dvd.2 (by rw [Nat.cast_pow]; exact x.1.2.1)).symm
  simp only [twinGoal, topGoal, x.1.1.1, x.1.1.2, x.2, this]

end IsShiftPair
end FiniteCoverTheory.Generic.Tests
