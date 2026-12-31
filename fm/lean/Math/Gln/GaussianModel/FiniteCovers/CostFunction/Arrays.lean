import Gln.GaussianModel.FiniteCovers.CostFunction.Defs

noncomputable section
namespace FiniteCoverTheory.Cost
open scoped ComplexConjugate

abbrev Arr (a : ℕ) := Idx a → ℂ
abbrev Coord (a : ℕ) := Idx a × Bool

variable {a N : ℕ} {ζ ζ' : ℂ} {R r : ℝ} {ω : Arr a}

def origin : Coord a := (0, false)

def coord : Arr a ≃ₗ[ℝ] (Coord a → ℝ) where
  toFun ω c := if c.2 then (ω c.1).im else (ω c.1).re
  invFun x k := ⟨x (k, false), x (k, true)⟩
  map_add' _ _ := by ext ⟨k, _ | _⟩ <;> simp
  map_smul' _ _ := by ext ⟨k, _ | _⟩ <;> simp
  left_inv _ := rfl
  right_inv _ := by ext ⟨k, _ | _⟩ <;> rfl

@[simp] theorem coord_false (ω : Arr a) (k) : coord ω (k, false) = (ω k).re := rfl
@[simp] theorem coord_true (ω : Arr a) (k) : coord ω (k, true) = (ω k).im := rfl
theorem coord_origin (ω : Arr a) : coord ω origin = (ω 0).re := rfl

theorem abs_coord_le (ω : Arr a) (c) : |coord ω c| ≤ ‖ω‖ := by
  rcases c with ⟨k, _ | _⟩
  exacts [(Complex.abs_re_le_norm _).trans (norm_le_pi_norm ω k), (Complex.abs_im_le_norm _).trans (norm_le_pi_norm ω k)]

theorem norm_le_of_coord (h : ∀ c, |coord ω c| ≤ r) : ‖ω‖ ≤ 2 * r :=
  (pi_norm_le_iff_of_nonempty _).2 fun k => (Complex.norm_le_abs_re_add_abs_im _).trans (by
    have := h (k, false); have := h (k, true); simp only [coord_false, coord_true] at *; linarith)

theorem monom_mul (ζ ζ' : ℂ) : (monom (ζ * ζ') : Arr a) = monom ζ * monom ζ' := by ext k; simp [monom, mul_pow]; ring
@[simp] theorem monom_one : (monom 1 : Arr a) = 1 := by ext k; simp [monom]
@[simp] theorem monom_at_zero (ζ : ℂ) : monom ζ (0 : Idx a) = 1 := by simp [monom]
theorem monom_inv_mul (h : ζ ≠ 0) : (monom ζ⁻¹ * monom ζ : Arr a) = 1 := by rw [← monom_mul, inv_mul_cancel₀ h, monom_one]
theorem monom_mul_inv (h : ζ ≠ 0) : (monom ζ * monom ζ⁻¹ : Arr a) = 1 := by rw [mul_comm, monom_inv_mul h]
@[simp] theorem coord_monom_origin (ζ : ℂ) (ω : Arr a) : coord (monom ζ * ω) origin = coord ω origin := by simp [coord_origin]

theorem norm_monom_le (h : ‖ζ‖ ≤ R) (o : 1 ≤ R) : ‖(monom ζ : Arr a)‖ ≤ R ^ (2 * a) := (pi_norm_le_iff_of_nonempty _).2 fun k => by
  rw [monom, norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add]
  exact (pow_le_pow_left₀ (norm_nonneg _) h _).trans (pow_le_pow_right₀ o (by have := k.1.2; have := k.2.2; omega))

theorem norm_monom_sub_le (h : ‖ζ‖ ≤ R) (h' : ‖ζ'‖ ≤ R) (o : 1 ≤ R) : ‖(monom ζ - monom ζ' : Arr a)‖ ≤ 2 * a * R ^ (2 * a) * ‖ζ - ζ'‖ := by
  let Q (n : ℕ) (x y : ℂ) : Prop := ‖x‖ ≤ R ^ n ∧ ‖y‖ ≤ R ^ n ∧ ‖x - y‖ ≤ n * R ^ n * ‖ζ - ζ'‖
  have mul {m n x y x' y'} (p : Q m x y) (q : Q n x' y') : Q (m + n) (x * x') (y * y') := by
    obtain ⟨p₁, p₂, p₃⟩ := p; obtain ⟨q₁, q₂, q₃⟩ := q
    refine ⟨by rw [norm_mul, pow_add]; gcongr, by rw [norm_mul, pow_add]; gcongr, ?_⟩
    rw [show x * x' - y * y' = (x - y) * x' + y * (x' - y') by ring]
    grw [norm_add_le, norm_mul, norm_mul, p₃, q₁, p₂, q₃]; apply le_of_eq; push_cast; ring
  have pow {x y} (p : Q 1 x y) (n : ℕ) : Q n (x ^ n) (y ^ n) := by
    induction n with
    | zero => simp [Q]
    | succ n i => simpa only [pow_succ] using mul i p
  have one : Q 1 ζ ζ' := ⟨by simpa, by simpa, by simpa using le_mul_of_one_le_left (norm_nonneg _) o⟩
  have bar : Q 1 (conj ζ) (conj ζ') := by simpa only [Q, ← map_sub, Complex.norm_conj] using one
  refine (pi_norm_le_iff_of_nonempty _).2 fun k => (mul (pow one k.1) (pow bar k.2)).2.2.trans ?_
  have l : k.1.1 + k.2.1 ≤ 2 * a := by have := k.1.2; have := k.2.2; omega
  gcongr; exact_mod_cast l

def sigma : Arr a →ₗ[ℝ] ℝ where
  toFun ω := ∑ k, (ω k).re
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

theorem sigma_apply (ω : Arr a) : sigma ω = ∑ k, coord ω (k, false) := rfl
theorem sigma_eq_re (ω : Arr a) : sigma ω = (∑ k, ω k).re := by simp [sigma_apply]

theorem abs_sigma_le (ω : Arr a) : |sigma ω| ≤ (a + 1) ^ 2 * ‖ω‖ := by
  grw [sigma_apply, Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ _ fun k _ => abs_coord_le ω _]; simp [sq]

variable (a) in
def lattice : Subring (Arr a) := (GaussianInt.toComplex.compLeft (Idx a)).range

theorem mem_lattice_iff : ω ∈ lattice a ↔ ∀ k, ∃ g : GaussianInt, g = ω k := by
  simp only [lattice, RingHom.mem_range, funext_iff, Classical.skolem]; rfl

def ofInt : (Coord a → ℤ) →+ Arr a := .mk' (fun m => coord.symm fun c => m c) fun _ _ => by rw [← map_add]; congr 1; ext; simp

@[simp] theorem coord_ofInt (m : Coord a → ℤ) (c) : coord (ofInt m) c = m c := by simp [ofInt]

theorem ofInt_mem (m : Coord a → ℤ) : ofInt m ∈ lattice a := mem_lattice_iff.2 fun k =>
  ⟨⟨m (k, false), m (k, true)⟩, GaussianInt.toComplex_def₂ _⟩

theorem mem_lattice : ω ∈ lattice a ↔ ∃ m, ω = ofInt m := by
  refine ⟨fun h => ?_, fun ⟨m, e⟩ => e ▸ ofInt_mem m⟩
  choose g e using mem_lattice_iff.1 h
  refine ⟨fun c => if c.2 then (g c.1).im else (g c.1).re, coord.injective (funext fun c => ?_)⟩
  rw [coord_ofInt]; rcases c with ⟨k, _ | _⟩ <;> simp [← e]

theorem monom_mem (π : GaussianInt) : monom (π : ℂ) ∈ lattice a :=
  mem_lattice_iff.2 fun k => ⟨π ^ k.1.1 * star π ^ k.2.1, by simp [monom]⟩

theorem smul_monom_mem {p : ℕ} {π : GaussianInt} (h : p * ζ = π) : (p : ℝ) ^ (2 * a) • monom ζ ∈ lattice a := mem_lattice_iff.2 fun k => by
  obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le (by have := k.1.2; have := k.2.2; omega : k.1.1 + k.2.1 ≤ 2 * a)
  refine ⟨p ^ j * (π ^ k.1.1 * star π ^ k.2.1), ?_⟩
  simp [monom, ← h, e]; ring

def intPart (ω : Arr a) (c : Coord a) : ℤ := ⌊coord ω c⌋

theorem norm_sub_intPart (ω : Arr a) : ‖ω - ofInt (intPart ω)‖ ≤ 2 := (norm_le_of_coord (r := 1) fun c => by
  simpa [intPart, Int.abs_fract] using (Int.fract_lt_one _).le).trans (by simp)

theorem norm_sub_smul_intPart {u : ℝ} (p : 0 < u) (ω : Arr a) : ‖ω - u • ofInt (intPart (u⁻¹ • ω))‖ ≤ 2 * u := by
  have := mul_le_mul_of_nonneg_left (norm_sub_intPart (u⁻¹ • ω)) p.le
  rwa [← norm_smul_of_nonneg p.le, smul_sub, smul_inv_smul₀ p.ne', mul_comm] at this

abbrev Vec (a N : ℕ) := Coord a → ZMod N

def Vec.arr (x : Vec a N) : Arr a := ofInt fun c => (x c).val

@[simps!] def Vec.of : (Coord a → ℤ) →+ Vec a N := .mk' (fun m c => m c) fun _ _ => by ext; simp

@[simp] theorem Vec.coord_array_eq_val (x : Vec a N) (c) : coord x.arr c = (x c).val := by rw [arr, coord_ofInt, Int.cast_natCast]

theorem Vec.norm_array_le [NeZero N] (x : Vec a N) : ‖x.arr‖ ≤ 2 * N :=
  norm_le_of_coord fun c => by rw [coord_array_eq_val, Nat.abs_cast]; exact_mod_cast (x c).val_le

theorem Vec.array_add_of_no_overflow [NeZero N] {x : Vec a N} {m} (h : ∀ c, ((x c).val + m c : ℤ) ∈ Set.Ico (0 : ℤ) N) : Vec.arr (x + of m) = x.arr + ofInt m := by
  rw [arr, arr, ← map_add]; congr 1; ext c
  rw [show (x + of m : Vec a N) c = (((x c).val + m c : ℤ) : ZMod N) by simp, ZMod.val_intCast]
  exact Int.emod_eq_of_lt (h c).1 (h c).2

end FiniteCoverTheory.Cost
