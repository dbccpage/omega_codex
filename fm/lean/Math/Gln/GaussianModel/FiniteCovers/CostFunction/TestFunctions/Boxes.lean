import Gln.GaussianModel.FiniteCovers.CostFunction.Arrays
import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.Carries

noncomputable section
namespace FiniteCoverTheory.Cost.Tests
open Entropy Real

variable {a : ℕ} {Ω I α : Type} [Fintype Ω] [Fintype I] {A A' Δ : Arr a} {ζ ρ : ℂ} {b B B' W E : ℝ} {k : Ω → α} {R : Ω → Ω → Prop}

theorem coord_sub_le (x y : Arr a) (c) : |coord x c - coord y c| ≤ ‖x - y‖ := by simpa using abs_coord_le (x - y) c

theorem norm_mul_le_of {x y : Arr a} (h : ‖x‖ ≤ b) (k : ‖y‖ ≤ B) : ‖x * y‖ ≤ b * B := norm_mul_le_of_le h k

theorem abs_le_abs_sub_int {x : ℝ} (h : |x| < 1 / 2) (m : ℤ) : |x| ≤ |x - m| := by
  rcases eq_or_ne m 0 with rfl | n
  · simp
  have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs n
  linarith [abs_sub_abs_le_abs_sub (m : ℝ) x, abs_sub_comm x m]

def Rounds (E : ℝ) (A : Arr a) (ζ : ℂ) : Prop := ‖A - monom ζ‖ ≤ (4 * E ^ 3)⁻¹

theorem Rounds.le (h : Rounds E A ζ) (p : 0 < E) {x y : Arr a} (m : ‖x‖ ≤ 2 * E) (n : ‖y‖ ≤ 2 * E) :
    ‖A * x - A * y - monom ζ * (x - y)‖ ≤ 1 / E ^ 2 := by
  rw [← mul_sub, ← sub_mul]; exact (norm_mul_le_of h (norm_sub_le_of_le m n)).trans_eq (by field_simp; norm_num)

structure InBox (ζ : ℂ) (B W E : ℝ) (Δ : Arr a) : Prop where
  le : ‖monom ζ * Δ‖ ≤ B * W
  near : ∃ l ∈ lattice a, ‖monom ζ * Δ - l‖ ≤ B / E ^ 2

def box (A : Arr a) (W E : ℝ) (ω : I → Arr a) (i : I) (c : Coord a) : ℤ × ℤ :=
  (⌊E ^ 2 * Int.fract (coord (A * ω i) c)⌋, ⌊coord (A * ω i) c / W⌋)

variable {ω : Ω → I → Arr a} (size : ∀ s i, ‖ω s i‖ ≤ 2 * E) (r : Rounds E A ζ) (w : 1 ≤ W) (e : 3 ≤ E)

section
include size r w e

theorem inBox_of_eq {s s'} (h : box A W E (ω s) = box A W E (ω s')) (i) : InBox ζ 3 W E (ω s i - ω s' i) := by
  have r := r.le (by linarith) (size s i) (size s' i)
  rw [norm_sub_rev] at r
  have : 1 / E ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  constructor
  · have : ‖A * ω s i - A * ω s' i‖ ≤ 2 * W := norm_le_of_coord fun c => by
      have := (Int.abs_sub_lt_one_of_floor_eq_floor congr(($h i c).2)).le
      rwa [← sub_div, abs_div, abs_of_pos (by linarith : 0 < W), div_le_one (by linarith), ← Pi.sub_apply, ← map_sub] at this
    linarith [norm_sub_norm_le (monom ζ * (ω s i - ω s' i)) (A * ω s i - A * ω s' i)]
  refine ⟨_, ofInt_mem (intPart (A * ω s i) - intPart (A * ω s' i)), (norm_sub_le_norm_sub_add_norm_sub ..).trans
    ((add_le_add r (norm_le_of_coord (r := 1 / E ^ 2) fun c => ?_)).trans_eq (by ring))⟩
  have := (Int.abs_sub_lt_one_of_floor_eq_floor congr(($h i c).1)).le
  rw [← mul_sub, abs_mul, abs_sq, ← le_div_iff₀' (by positivity)] at this
  convert this using 2; simp only [map_sub, Pi.sub_apply, coord_ofInt, intPart, Int.fract]; ring

theorem near_box (h : Near k b R) (p : 0 ≤ B') (l : B' + 2 ≤ B) (m : ∀ s s', R s s' → ∀ i, InBox ζ B' W E (ω s i - ω s' i)) :
    given (fun s => box A W E (ω s)) k ≤ b + 3 * carry I (Coord a) B := by
  have r (s s' i) := r.le (by linarith) (size s i) (size s' i)
  have B0 : 0 ≤ B := by linarith
  have h := h.shrink (fun s i c => Int.fract (coord (A * ω s i) c)) B0 (half_pos one_pos) fun s s' _ i c =>
    (abs_sub_le_of_nonneg_of_le (Int.fract_nonneg _) (Int.fract_lt_one _).le (Int.fract_nonneg _) (Int.fract_lt_one _).le).trans (by linarith)
  have h := h.floor (fun s i c => E ^ 2 * Int.fract (coord (A * ω s i) c)) B0 fun s s' x i c => by
    obtain ⟨_, mem, n⟩ := (m s s' x.1 i).near
    obtain ⟨z, rfl⟩ := mem_lattice.1 mem
    have n := (coord_sub_le _ _ c).trans ((norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add (r s s' i) n))
    have := (abs_le_abs_sub_int (x.2 i c) (z c - ⌊coord (A * ω s i) c⌋ + ⌊coord (A * ω s' i) c⌋)).trans (le_of_eq_of_le (by
      simp only [map_sub, Pi.sub_apply, coord_ofInt, Int.fract]; push_cast; congr 1; ring) n)
    rw [← add_div, le_div_iff₀' (by positivity)] at this
    rw [← mul_sub, abs_mul, abs_sq]; linarith
  have h := h.floor (fun s i c => coord (A * ω s i) c / W) B0 fun s s' x i c => by
    have : 1 / E ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    rw [← sub_div, abs_div, abs_of_pos (by linarith : 0 < W), ← le_sub_iff_add_le, div_le_iff₀ (by linarith)]
    nlinarith [coord_sub_le (A * ω s i) (A * ω s' i) c, r s s' i, (m s s' x.1.1 i).le,
      norm_sub_norm_le (A * ω s i - A * ω s' i) (monom ζ * (ω s i - ω s' i))]
  exact (h.given_le fun s s' x => funext₂ fun i c => Prod.ext (x.1.2 i c) (x.2 i c)).trans_eq (by ring)

theorem given_box (r' : Rounds E A' (ρ * ζ)) {q : ℕ} (p : 0 < q) (m : (q : ℝ) • monom ρ ∈ lattice a) (l : 2 * q ≤ B)
    (n : 3 * ‖(monom ρ : Arr a)‖ + 2 ≤ B) : given (fun s => box A' W E (ω s)) (fun s => box A W E (ω s)) ≤ 4 * carry I (Coord a) B := by
  have h := (Near.refl fun s => box A W E (ω s)).shrink (fun s i c => Int.fract (coord (monom ζ * ω s i) c / q)) (δ := 1 / (2 * q))
    (le_trans (by positivity) l) (by positivity) fun s s' _ i c => (abs_sub_le_of_nonneg_of_le (Int.fract_nonneg _) (Int.fract_lt_one _).le
      (Int.fract_nonneg _) (Int.fract_lt_one _).le).trans (by rwa [mul_one_div, one_le_div (by positivity)])
  refine (near_box size r' w e h (by positivity) n fun s s' x i => ?_).trans_eq (by ring)
  obtain ⟨le, _, mem, near⟩ := inBox_of_eq size r w e x.1 i
  obtain ⟨z, rfl⟩ := mem_lattice.1 mem
  let y (c) := ⌊coord (monom ζ * ω s i) c / q⌋ - ⌊coord (monom ζ * ω s' i) c / q⌋
  have : z = q • y := funext fun c => by
    have a := (coord_sub_le _ _ c).trans (near.trans (by rw [div_le_iff₀ (by positivity)]; nlinarith : 3 / E ^ 2 ≤ 1 / 2))
    have b := mul_lt_mul_of_pos_right (x.2 i c) (abs_pos.2 (by positivity : (q : ℝ) ≠ 0))
    rw [← abs_mul, Nat.abs_cast, show 1 / (2 * q) * (q : ℝ) = 1 / 2 by field_simp] at b
    simp only [Int.fract, sub_mul, div_mul_cancel₀ _ (by positivity : (q : ℝ) ≠ 0), abs_lt] at b
    simp only [mul_sub, map_sub, Pi.sub_apply, coord_ofInt, abs_le] at a
    refine sub_eq_zero.1 (Int.abs_lt_one_iff.1 ((Int.cast_lt (R := ℝ)).1 ?_))
    simp only [y, Pi.smul_apply, nsmul_eq_mul]; push_cast; rw [abs_lt]; constructor <;> linarith
  refine ⟨?_, _, mul_mem m (ofInt_mem y), ?_⟩ <;> rw [monom_mul, mul_assoc]
  · exact (norm_mul_le_of le_rfl le).trans_eq (by ring)
  · rw [smul_mul_assoc, ← mul_smul_comm, ← mul_sub, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← this]
    exact (norm_mul_le_of le_rfl near).trans_eq (by ring)

end

abbrev DigitLevelRegister (I : Type) (a E : ℕ) := I → Vec a (E ^ 3)

def DigitLevelRegister.vec {E : ℕ} (x : DigitLevelRegister I a E) (i : I) : Arr a := ((E : ℝ) ^ 2)⁻¹ • (x i).arr

variable {E : ℕ} [NeZero E] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem DigitLevelRegister.norm_le (x : DigitLevelRegister I a E) (i) : ‖x.vec i‖ ≤ 2 * E := by
  rw [DigitLevelRegister.vec, norm_smul]; grw [Vec.norm_array_le]; exact le_of_eq (by simp; field_simp)

theorem logb_card_rung_eq : logb 2 (Fintype.card (DigitLevelRegister I a E)) = Fintype.card I * (Fintype.card (Coord a) * logb 2 (E ^ 3)) := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, logb_pow, logb_pow, Nat.cast_pow]

theorem ent_box_le (w : 1 ≤ W) (l : W ≤ E) (m : 16 * ‖A‖ + 12 ≤ B) : ent (fun s : DigitLevelRegister I a E => box A W E s.vec) +
    Fintype.card I * (Fintype.card (Coord a) * logb 2 W) ≤ logb 2 (Fintype.card (DigitLevelRegister I a E)) + carry I (Coord a) B := by
  have size (s s' : DigitLevelRegister I a E) (i c) : |coord (A * s.vec i) c - coord (A * s'.vec i) c| ≤ ‖A‖ * (2 * E + 2 * E) :=
    (coord_sub_le ..).trans (mul_sub A .. ▸ norm_mul_le_of le_rfl (norm_sub_le_of_le (s.norm_le i) (s'.norm_le i)))
  have p := norm_nonneg A
  have Ep := NeZero.pos E
  generalize ‖A‖ = K at *
  have B0 : 0 ≤ B := by linarith
  have h := (Near.refl fun _ : DigitLevelRegister I a E => ()).floor (B := E ^ 2 + 1) (fun s i c => E ^ 2 * Int.fract (coord (A * s.vec i) c)) (by positivity)
    fun s s' _ i c => by
      rw [← mul_sub, abs_mul, abs_sq, add_le_add_iff_right]
      exact mul_le_of_le_one_right (sq_nonneg _) (abs_sub_le_of_nonneg_of_le (Int.fract_nonneg _) (Int.fract_lt_one _).le (Int.fract_nonneg _) (Int.fract_lt_one _).le)
  have h := h.floor (B := K * (2 * E + 2 * E) / W + 1) (fun s i c => coord (A * s.vec i) c / W) (by positivity) fun s s' _ i c => by
    rw [← sub_div, abs_div, abs_of_pos (by linarith : 0 < W), add_le_add_iff_right]; exact div_le_div_of_nonneg_right (size s s' i c) (by linarith)
  have h := h.given_le (k' := fun s : DigitLevelRegister I a E => box A W E s.vec) fun s s' x => funext₂ fun i c => congrArg₂ Prod.mk (x.1.2 i c) (x.2 i c)
  have := logb_le_logb_of_le one_lt_two (x := (E ^ 2 + 1 + 2) * ((K * (2 * E + 2 * E) / W + 1 + 2) * W)) (y := E ^ 3 * (B + 2)) (by positivity) (by
    calc _ ≤ 4 * E ^ 2 * ((4 * K + 3) * E) := mul_le_mul (by nlinarith only [w, l]) (by field_simp; linarith only [l]) (by positivity) (by positivity)
      _ ≤ _ := by nlinarith only [(by positivity : (0 : ℝ) ≤ E ^ 3), m])
  rw [logb_mul, logb_mul, logb_mul] at this
  rotate_left; iterate 6 positivity
  rw [given_const] at h; rw [logb_card_rung_eq]; unfold carry at h ⊢
  linarith only [h, mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ Fintype.card I * Fintype.card (Coord a))]

theorem abs_forgets_sub (ne : ζ ≠ 0) (r : Rounds E A ζ) (w : 1 ≤ W) (e : (3 : ℝ) ≤ E) (l : W ≤ E) (m : 16 * ‖A‖ + 12 ≤ B) (n : 3 * ‖(monom ζ⁻¹ : Arr a)‖ ≤ B) :
    |given id (fun s : DigitLevelRegister I a E => box A W E s.vec) - Fintype.card I * (Fintype.card (Coord a) * logb 2 W)| ≤ 2 * carry I (Coord a) B := by
  have B0 : 12 ≤ B := by linarith [norm_nonneg A]
  have c0 := carry_nonneg (I := I) (J := Coord a) (B := B) (by linarith)
  refine abs_le.2 ⟨by rw [given_id]; linarith only [ent_box_le (I := I) w l m, c0], ?_⟩
  have box {s s' : DigitLevelRegister I a E} := inBox_of_eq (ω := DigitLevelRegister.vec) DigitLevelRegister.norm_le r w e (s := s) (s' := s')
  have half : 3 / (E : ℝ) ^ 2 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith only [e]
  have h := (Near.refl fun s : DigitLevelRegister I a E => Tests.box A W E s.vec).shrink (B := 6 * W) (fun s i => coord (monom ζ * s.vec i)) (by positivity)
    (half_pos one_pos) fun s s' x i c => (coord_sub_le ..).trans (by rw [← mul_sub]; exact (box x i).le.trans_eq (by ring))
  have h := h.int (B := B) (fun s i c => (s i c).val) (by linarith) fun s s' x i c => by
    obtain ⟨_, mem, near⟩ := (box x.1 i).near
    obtain ⟨z, rfl⟩ := mem_lattice.1 mem
    have : z = 0 := funext fun c => Int.abs_lt_one_iff.1 ((Int.cast_lt (R := ℝ)).1 (by
      have a := (coord_sub_le _ _ c).trans (near.trans half)
      simp only [mul_sub, map_sub, Pi.sub_apply, coord_ofInt, abs_le] at a
      push_cast; rw [abs_lt]; constructor <;> linarith only [a, abs_lt.1 (x.2 i c)]))
    rw [this, map_zero, sub_zero] at near
    have := norm_mul_le_of (x := monom ζ⁻¹) le_rfl near
    rw [← mul_assoc, monom_inv_mul ne, one_mul] at this
    have := (coord_sub_le _ _ c).trans this
    simp only [DigitLevelRegister.vec, map_smul, Pi.smul_apply, Vec.coord_array_eq_val, smul_eq_mul, ← mul_sub, abs_mul, abs_inv, abs_sq] at this
    rw [← mul_div_assoc, inv_mul_eq_div, div_le_div_iff_of_pos_right (by positivity)] at this
    simp only [Int.cast_natCast]; linarith only [this, n]
  have h := h.given_le (k' := id) fun s s' x => funext₂ fun i c => ZMod.val_injective _ (Int.ofNat_inj.1 congr($(x.2) i c))
  have := logb_le_logb_of_le one_lt_two (x := 6 * W + 2) (y := W * (B + 2)) (by positivity) (by nlinarith only [w, B0])
  rw [logb_mul (by positivity) (by positivity)] at this
  unfold carry at h ⊢
  linarith only [h, mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ Fintype.card I * Fintype.card (Coord a))]

end FiniteCoverTheory.Cost.Tests
