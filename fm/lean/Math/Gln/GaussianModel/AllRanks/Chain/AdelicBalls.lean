import Gln.GaussianModel.AllRanks.TestFunctions.Defs

noncomputable section

namespace Grand

open MeasureTheory Filter Topology 𝔸 Matrix

structure Window where
  den : ℕ
  mod : ℕ
  size : ℕ
  den_mul_mod : den * mod = size
  size_ne_zero : size ≠ 0

namespace Window

variable {n : ℕ} (N : Window)

instance : NeZero N.size := ⟨N.size_ne_zero⟩
instance : NeZero N.den := ⟨left_ne_zero_of_mul (N.den_mul_mod ▸ N.size_ne_zero)⟩
instance : NeZero N.mod := ⟨right_ne_zero_of_mul (N.den_mul_mod ▸ N.size_ne_zero)⟩

abbrev sym (M : ℕ) [NeZero M] : Window := ⟨M, M, M ^ 2, (sq M).symm, NeZero.ne _⟩

abbrev int (M : ℕ) [NeZero M] : Window := ⟨1, M, M, one_mul M, NeZero.ne _⟩

abbrev of (D M : ℕ) [NeZero D] [NeZero M] : Window := ⟨D, M, D * M, rfl, NeZero.ne _⟩

abbrev Cell (n : ℕ) := Fin n → ZMod N.size

abbrev Point (n : ℕ) := Euc (Fin n) × N.Cell n

theorem den_ne_zero : (N.den : ℚ) ≠ 0 := NeZero.ne _

theorem inv_mul_size : (N.den : ℚ)⁻¹ * N.size = N.mod := by rw [← N.den_mul_mod, Nat.cast_mul, inv_mul_cancel_left₀ N.den_ne_zero]

theorem exists_int (y : Zhat) : ∃ m : ℤ, y.1 - m ∈ multiples N.size := by simpa using exists_int_sub_mem (mem_multiples_one.2 y.2) N.size_ne_zero

theorem exists_residue : ∃ f : Zhat →+* ZMod N.size, ∀ y, f y = 0 ↔ y.1 ∈ multiples N.size := by
  choose f h using N.exists_int
  have key (y : Zhat) (m : ℤ) : (f y : ZMod N.size) = m ↔ y.1 - m ∈ multiples N.size := by
    rw [eq_comm, ← int_sub_mem_iff one_ne_zero, one_mul, ← add_mem_cancel_left (h y)]; simp
  refine ⟨.mk' ⟨⟨fun y => f y, ?_⟩, fun x y => ?_⟩ fun x y => ?_, fun y => by simpa using! key y 0⟩
  · simpa using key 1 1
  · refine ((key _ (f x * f y)).2 ?_).trans (Int.cast_mul _ _)
    have a := mul_mem_multiples (h x) (mem_multiples_one.2 y.2)
    have b := zsmul_mem (h y) (f x)
    rw [mul_one] at a
    convert add_mem a b using 1; push_cast [zsmul_eq_mul]; ring
  · refine ((key _ (f x + f y)).2 ?_).trans (Int.cast_add _ _)
    convert add_mem (h x) (h y) using 1; push_cast; ring

def residue : Zhat →+* ZMod N.size := N.exists_residue.choose

theorem residue_eq_zero {y : Zhat} : N.residue y = 0 ↔ y.1 ∈ multiples N.size := N.exists_residue.choose_spec y

def lift (a : N.Cell n) : Fin n → 𝔸f := Test.cellPoint (N.den : ℚ)⁻¹ a

def point (x : N.Point n) : Fin n → 𝔸 := vec x.1 (N.lift x.2)

def InCell (y : Fin n → 𝔸f) (a : N.Cell n) : Prop := y - N.lift a ∈ lattice (Fin n) N.mod

structure Fits {E : Type} [Zero E] (f : (Fin n → 𝔸) → E) : Prop where
  support {x} : f x ≠ 0 → finite x ∈ lattice (Fin n) (N.den : ℚ)⁻¹
  periodic {x y} : real x = real y → finite x - finite y ∈ lattice (Fin n) N.mod → f x = f y

variable {N} {y y' : Fin n → 𝔸f} {a b : N.Cell n} {E : Type} [Zero E] {f : (Fin n → 𝔸) → E}

@[simp] theorem lift_zero : N.lift (0 : N.Cell n) = 0 := by ext; simp [lift, Test.cellPoint]
@[simp] theorem point_zero : N.point (0 : N.Point n) = 0 := by simp [point]
theorem inCell_lift (a : N.Cell n) : N.InCell (N.lift a) a := by simp [InCell]
theorem inCell_zero : N.InCell y 0 ↔ y ∈ lattice (Fin n) N.mod := by simp [InCell]

theorem InCell.of_sub (h : N.InCell y a) (s : y' - y ∈ lattice (Fin n) N.mod) : N.InCell y' a := by simpa [InCell] using add_mem s h
theorem InCell.sub_mem (h : N.InCell y a) (h' : N.InCell y' a) : y - y' ∈ lattice (Fin n) N.mod := by simpa using _root_.sub_mem h h'

theorem inCell_int (m : Fin n → ℤ) : N.InCell (ratToFinite fun i => (N.den : ℚ)⁻¹ * m i) fun i => m i := mem_lattice.2 fun i => by
  rw [← inv_mul_size]
  exact (int_sub_mem_iff (inv_ne_zero N.den_ne_zero) (b := (m i : ZMod N.size).val)).2 (by simp)

theorem inCell_residue (v : Fin n → Zhat) : N.InCell ((N.den : ℚ)⁻¹ • fun i => (v i).1) fun i => N.residue (v i) := by
  choose m h using fun i => N.exists_int (v i)
  have e (i) : N.residue (v i) = m i := by simpa [sub_eq_zero] using (N.residue_eq_zero (y := v i - m i)).2 (h i)
  simp only [e]
  refine (inCell_int m).of_sub (mem_lattice.2 fun i => ?_)
  simpa [inv_mul_size, Algebra.smul_def, mul_sub] using smul_mem_multiples (N.den : ℚ)⁻¹ (h i)

theorem exists_inCell : (∃ a, N.InCell y a) ↔ y ∈ lattice (Fin n) (N.den : ℚ)⁻¹ := by
  simp only [InCell, ← inv_mul_size]
  exact ⟨fun ⟨_, h⟩ => mem_of_cellPoint h, fun h => (existsUnique_cellPoint (inv_ne_zero N.den_ne_zero) h _).exists⟩

theorem InCell.mem (h : N.InCell y a) : y ∈ lattice (Fin n) (N.den : ℚ)⁻¹ := exists_inCell.1 ⟨a, h⟩

theorem InCell.add (h : N.InCell y a) (h' : N.InCell y' b) : N.InCell (y + y') (a + b) := by
  refine .of_sub (y := N.lift a + N.lift b) ?_ (by rw [add_sub_add_comm]; exact add_mem h h')
  convert inCell_int (N := N) fun i => (a i).val + (b i).val using 1
  · ext; simp [lift, Test.cellPoint, mul_add, -ZMod.natCast_val]
  · ext; simp

theorem InCell.zsmul (h : N.InCell y a) (k : ℤ) : N.InCell (k • y) (k • a) := by
  refine .of_sub (y := k • N.lift a) ?_ (by rw [← smul_sub]; exact zsmul_mem h k)
  convert inCell_int (N := N) fun i => k * (a i).val using 1
  · ext; simp [lift, Test.cellPoint, mul_left_comm, -ZMod.natCast_val]
  · ext; simp

theorem InCell.neg (h : N.InCell y a) : N.InCell (-y) (-a) := by simpa using h.zsmul (-1)
theorem InCell.sub (h : N.InCell y a) (h' : N.InCell y' b) : N.InCell (y - y') (a - b) := by simpa [sub_eq_add_neg] using h.add h'.neg

theorem InCell.unique (h : N.InCell y a) (h' : N.InCell y b) : a = b := by
  have := existsUnique_cellPoint (inv_ne_zero N.den_ne_zero) h.mem N.size
  rw [inv_mul_size] at this
  exact this.unique h h'

theorem Fits.eq (h : N.Fits f) (c : N.InCell y a) (u) : f (vec u y) = f (N.point (u, a)) := h.periodic rfl c
theorem Fits.mono {N' : Window} (h : N.Fits f) (d : N.den ∣ N'.den) (m : N.mod ∣ N'.mod) : N'.Fits f :=
  ⟨fun z => lattice_inv_le d (NeZero.ne _) (h.support z), fun a b => h.periodic a (lattice_le_of_dvd m b)⟩

theorem fits_of_level {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Test (Fin n) E} (d : φ.level ∣ N.den) (m : φ.level ∣ N.mod) :
    N.Fits φ := ⟨fun z => lattice_inv_le d (NeZero.ne _) (φ.hasLevel.support z), fun a b => φ.hasLevel.periodic a (lattice_le_of_dvd m b)⟩

variable (N) in
def image (H : AddSubgroup (Fin n → 𝔸)) : AddSubgroup (N.Point n) where
  carrier := {x | ∃ y, N.InCell y x.2 ∧ vec x.1 y ∈ H}
  zero_mem' := ⟨0, inCell_zero.2 (zero_mem _), H.zero_mem⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.add c, H.add_mem b d⟩
  neg_mem' := fun ⟨_, a, b⟩ => ⟨_, a.neg, H.neg_mem b⟩

theorem mem_image {H : AddSubgroup (Fin n → 𝔸)} {x : N.Point n} : x ∈ N.image H ↔ ∃ y, N.InCell y x.2 ∧ vec x.1 y ∈ H := Iff.rfl

theorem image_mono : Monotone (N.image (n := n)) := fun _ _ h _ ⟨y, a, b⟩ => ⟨y, a, h b⟩

end Window

end Grand
