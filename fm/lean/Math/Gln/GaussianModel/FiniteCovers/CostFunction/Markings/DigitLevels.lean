import Gln.GaussianModel.FiniteCovers.CostFunction.Arrays
import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.WordsAndCarries
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Preliminaries.Carries

noncomputable section
namespace FiniteCoverTheory.Cost.Marks
open Entropy Isolation

variable {a n n₀ t k N : ℕ} {e f : ℤ} {ω : Arr a} {ζ : ℂ}

@[irreducible] def dim (a : ℕ) : ℕ := Fintype.card (Coord a)

theorem card_coord : Fintype.card (Coord a) = dim a := by rw [dim]
theorem dim_pos (a) : 0 < dim a := card_coord ▸ Fintype.card_pos
theorem le_two_pow (n : ℕ) : (n : ℝ) ≤ 2 ^ (n : ℤ) := mod_cast n.lt_two_pow_self.le
theorem card_coord_le : (Fintype.card (Coord a) : ℝ) ≤ 2 ^ (dim a : ℤ) := card_coord ▸ le_two_pow _
theorem card_idx_le : (Fintype.card (Idx a) : ℝ) ≤ 2 ^ (dim a : ℤ) := le_trans (Nat.cast_le.2 (by simp)) card_coord_le

theorem Below.coord (h : Below e ω) (c) : Below e (coord ω c) := ⟨(abs_coord_le ..).trans h.1⟩

theorem below_of_coord (h : ∀ c, Below e (coord ω c)) : Below (e + 1) ω :=
  ⟨(norm_le_of_coord fun c => (h c).abs).trans (by rw [two_add, zpow_one, mul_comm])⟩

theorem Below.sigma (h : Below e ω) : Below (dim a + e) (sigma ω) :=
  ⟨by grw [Real.norm_eq_abs, abs_sigma_le, h.1, two_add, ← card_idx_le]; simp [sq]⟩

def form (ζ : ℂ) : Arr a →ₗ[ℝ] ℝ := sigma ∘ₗ .mulLeft ℝ (monom ζ⁻¹)

theorem form_apply (ζ : ℂ) (ω : Arr a) : form ζ ω = sigma (monom ζ⁻¹ * ω) := rfl

theorem ofInt_single (c : Coord a) (j : ℤ) : ofInt (Pi.single c j) = Pi.single c.1 (if c.2 then j * Complex.I else j) := by
  refine coord.injective (funext fun d => ?_)
  rw [coord_ofInt]
  rcases c with ⟨c, _ | _⟩ <;> rcases d with ⟨d, _ | _⟩ <;> by_cases h : d = c <;> simp [h]

@[simp] theorem form_single (ζ : ℂ) (j : ℤ) : form ζ (ofInt (Pi.single (origin : Coord a) j)) = j := by
  simp [form_apply, sigma_eq_re, ofInt_single, origin, Pi.single_apply]

abbrev Move (a : ℕ) := Coord a → ℤ

def amount (n : ℕ) : Move a →+ Arr a := (2 : ℝ) ^ (-200 * n : ℤ) • ofInt

theorem amount_apply (m : Move a) : amount n m = (2 : ℝ) ^ (-200 * n : ℤ) • ofInt m := rfl

theorem ofInt_eq (n : ℕ) (m : Move a) : ofInt m = (2 : ℝ) ^ (200 * n : ℤ) • amount n m := by rw [amount_apply, smul_smul, ← two_add]; simp

theorem amount_pow (m : Move a) (j : ℕ) : amount n (2 ^ j • m) = (2 : ℝ) ^ j • amount n m := by
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]; simp

def lift (n n₀ : ℕ) : Move a →+ Move a := 2 ^ (200 * (n - n₀)) • AddMonoidHom.id _

theorem amount_lift (l : n₀ ≤ n) (m : Move a) : amount n (lift n n₀ m) = amount n₀ m := by
  refine (amount_pow m _).trans ?_
  rw [amount_apply, amount_apply, smul_smul, ← zpow_natCast, ← two_add]; congr 2; omega

theorem exists_amount (n : ℕ) (ω : Arr a) : ∃ m, Below (1 + -200 * n) (ω - amount n m) :=
  ⟨_, ⟨(norm_sub_smul_intPart (by positivity) ω).trans (by rw [two_add, zpow_one])⟩⟩

@[irreducible] def modulus (n : ℕ) : ℕ := 2 ^ (400 * n)

instance : NeZero (modulus n) := by rw [modulus]; infer_instance

theorem cast_modulus : (modulus n : ℝ) = 2 ^ (400 * n : ℤ) := by rw [modulus]; norm_cast

abbrev DigitLevel (a n : ℕ) := Vec a (modulus n)

def value (x : DigitLevel a n) : Arr a := amount n fun c => (x c).val

theorem below_val [NeZero N] (h : (N : ℝ) = 2 ^ e) (j : ZMod N) : Below e (j.val : ℝ) := .of_le (by positivity) (h ▸ mod_cast j.val_le)

theorem below_amount {m : Move a} (h : ∀ c, Below e (m c : ℝ)) : Below (-200 * n + (e + 1)) (amount n m) :=
  (Below.zpow _).smul (below_of_coord (by simpa using h))

theorem below_value (x : DigitLevel a n) : Below (200 * n + 1) (value x) :=
  (below_amount (e := 400 * n) fun c => by simpa only [Int.cast_natCast] using below_val cast_modulus (x c)).mono

theorem form_origin (ζ : ℂ) (x : DigitLevel a n) (j : ℤ) :
    ∃ i : ℤ, form ζ (value (x + Vec.of (Pi.single origin j))) = form ζ (value x) + 2 ^ (-200 * n : ℤ) * j + i := by
  obtain ⟨i, e⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((x origin).val + j) (x origin + j).val (modulus n)).1 (by simp)
  have : value (x + Vec.of (Pi.single origin j)) = value x + amount n (Pi.single origin (j + modulus n * i)) := by
    rw [value, value, ← map_add]; congr 1; ext c
    rcases eq_or_ne c origin with rfl | h
    · simp only [Pi.add_apply, Vec.of_apply, Pi.single_eq_same]; omega
    · simp [h]
  refine ⟨2 ^ (200 * n) * i, ?_⟩
  rw [this, map_add, amount_apply, map_smul, form_single, smul_eq_mul]; push_cast
  rw [mul_add, ← mul_assoc, cast_modulus, ← two_add, add_assoc, ← zpow_natCast]; congr 4; omega

theorem rare_close [NeZero N] {θ : ℝ} (s : 1 ≤ |θ| * N) (b : Below e θ) (x : ℝ) : Rare (e + 4) fun j : ZMod N => Close e (x + θ * j.val) := by
  have p : (0 : ℝ) < 2 ^ e := by positivity
  refine rare ((prob_mono₇ fun _ h => h.imp fun _ => Below.abs).trans ((Basics.pr_near_int_le s p.le x).trans ?_))
  rw [two_add]; norm_num; linarith [b.abs]

theorem rare_zmod_val_add_ne [NeZero N] (h : (N : ℝ) = 2 ^ f) {r : ℤ} (b : Below e (r : ℝ)) (p : 0 ≤ e) :
    Rare (e - f + 4) fun j : ZMod N => ((j + r).val : ℤ) ≠ j.val + r := by
  have i : Below (-f) (N : ℝ)⁻¹ := by rw [h, ← zpow_neg]; exact .zpow _
  refine (rare_close (e := e - f) (N := N) (by simp [NeZero.ne N]) i.mono 0).imp fun j => not_imp_comm.1 fun c => ?_
  exact_mod_cast Basics.val_add_eq (j := j) (r := r) (ε := 2 ^ (e - f)) (by simpa [div_eq_mul_inv, sub_eq_add_neg] using (b.mul i).abs)
    fun ⟨m, h⟩ => c ⟨m, ⟨by rwa [zero_add]⟩⟩

theorem rare_overflow {m : Move a} (h : Below (100 * n) (amount n m)) :
    Rare (dim a + 4 - 100 * n) fun x : DigitLevel a n => value (x + Vec.of m) ≠ value x + amount n m := by
  have b (c) := ((Below.zpow (200 * n)).smul h).coord c
  simp only [← ofInt_eq, coord_ofInt] at b
  refine (rare_exists (f := 4 - 100 * n) (Q := fun c (x : DigitLevel a n) => ((x c + m c).val : ℤ) ≠ (x c).val + m c) card_coord_le fun c =>
    rare_lens (.apply c) fun _ => (rare_zmod_val_add_ne cast_modulus (b c) (by omega)).imp (by simp)).imp fun x => not_imp_comm.1 fun e => ?_
  rw [value, value, ← map_add]; congr 1; ext c; exact not_not.1 fun h => e ⟨c, h⟩

def Sized (k : ℕ) (l : Arr a →ₗ[ℝ] ℝ) : Prop := ∃ c, 2 ^ (-k : ℤ) ≤ |l (ofInt (Pi.single c 1))| ∧ Below k (l (ofInt (Pi.single c 1)))

theorem sized_form (k ζ) : Sized k (form ζ : Arr a →ₗ[ℝ] ℝ) :=
  ⟨origin, by simpa using two_le_two (e := -k) (f := 0), (Below.zpow 0).congr (by simp)⟩

theorem word_of_close {x d : ℝ} (h : Close (e - t) d) (far : ¬Close e (2 ^ t * x)) : word t (x + d) = word t x := by
  obtain ⟨j, h⟩ := h
  have b := abs_le.1 (((Below.pow t).mul h).mono (f := e)).abs
  have far (j : ℤ) : 2 ^ e < |2 ^ t * x - j| := not_le.1 fun h => far ⟨j, ⟨h⟩⟩
  have u := far ⌊2 ^ t * x⌋; have v := far (⌊2 ^ t * x⌋ + 1)
  rw [abs_of_nonneg (sub_nonneg.2 (Int.floor_le _))] at u
  rw [Int.cast_add, Int.cast_one, abs_of_neg (sub_neg.2 (Int.lt_floor_add_one _))] at v
  rw [show x + d = x + (d - j) + j by ring, word_add_int, word, word]; congr 1
  exact Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩

theorem rare_word {l : Arr a →ₗ[ℝ] ℝ} (s : Sized n l) (w : t ≤ n) (d : dim a ≤ n) {m : Move a} (h : Below (100 * n) (amount n m))
    (c : Close (e - t) (l (amount n m))) (p : -90 * n ≤ e) :
    Rare (e + 5) fun x : DigitLevel a n => word t (l (value (x + Vec.of m))) ≠ word t (l (value x)) := by
  obtain ⟨i, lo, hi⟩ := s
  have near : Rare (e + 4) fun x : DigitLevel a n => Close e (2 ^ t * l (value x)) := rare_lens (.apply i) fun x => by
    refine (rare_close (N := modulus n) (e := e) ?_ (((Below.pow t).mul (.zpow (-200 * n))).mul hi).mono
      (2 ^ t * l (value (Function.update x i 0)))).imp fun j h => h.congr ?_
    · grw [abs_mul, ← lo, abs_of_pos (by positivity), cast_modulus, ← zpow_natCast, ← two_add, ← two_add, ← two_add]
      exact one_le_zpow₀ one_le_two (by omega)
    · have : value (Function.update x i j) = value (Function.update x i 0) + amount n (j.val • Pi.single i 1) := by
        rw [value, value, ← map_add]; congr 1; ext c; rw [Pi.add_apply, Pi.smul_apply]; by_cases h : c = i <;> simp [h]
      rw [show (Lens.apply i).set j x = Function.update x i j from rfl, this, map_add, map_nsmul, map_nsmul, amount_apply, map_smul, nsmul_eq_mul, smul_eq_mul]; ring
  refine (near.or (rare_overflow h)).imp fun x => not_imp_comm.1 fun h => ?_
  rw [not_or, not_not] at h
  rw [h.2, map_add, word_of_close c h.1]

end FiniteCoverTheory.Cost.Marks
