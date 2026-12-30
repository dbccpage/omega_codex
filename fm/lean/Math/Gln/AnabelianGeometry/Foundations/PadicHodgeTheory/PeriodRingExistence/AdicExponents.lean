import Mathlib

noncomputable section
open Classical

namespace PadicSections.G.IdealPowerFiltration

variable {R : Type} [CommRing R] (A : Subring R) (I : Ideal A) (πA : A)

def E (y : R) : Set ℤ :=
  {z | ∃ m n : ℕ, ∃ h : (πA : R) ^ m * y ∈ A, (⟨_, h⟩ : A) ∈ I ^ n ∧ z = (n : ℤ) - m}

structure Hyp : Prop where
  memI : πA ∈ I
  fin : ∀ y : R, ∃ m : ℕ, (πA : R) ^ m * y ∈ A
  nzd : ∀ y : R, (πA : R) * y = 0 → y = 0
  col : ∀ (n : ℕ) (a : A), πA * a ∈ I ^ (n + 1) → a ∈ I ^ n
  sep : ⨅ n, I ^ n = ⊥

variable {A I πA}

theorem E_down {y : R} {z z' : ℤ} (hz : z ∈ E A I πA y) (hle : z' ≤ z) : z' ∈ E A I πA y := by
  obtain ⟨m, n, h, hI, rfl⟩ := hz
  set d := ((n : ℤ) - m - z').toNat with hd
  have hd' : (d : ℤ) = (n : ℤ) - m - z' := Int.toNat_of_nonneg (by omega)
  have h2 : (πA : R) ^ (m + d) * y ∈ A := by
    rw [pow_add, mul_comm ((πA : R) ^ m), mul_assoc]
    exact A.mul_mem (A.pow_mem πA.2 d) h
  refine ⟨m + d, n, h2, ?_, by push_cast; omega⟩
  have he : (⟨_, h2⟩ : A) = πA ^ d * ⟨_, h⟩ := by
    apply Subtype.ext; simp only [Subring.coe_mul, SubmonoidClass.coe_pow]; ring
  rw [he]; exact Ideal.mul_mem_left _ _ hI

theorem E_zero (z : ℤ) : z ∈ E A I πA 0 := by
  refine E_down ⟨0, z.toNat, by simp, ?_, rfl⟩ (by omega)
  convert (I ^ z.toNat).zero_mem using 1
  exact Subtype.ext (by simp)

theorem eq_zero_of_uniformizer_pow_mul_eq_zero₂ (h : Hyp A I πA) (j : ℕ) (y : R) (hy : (πA : R) ^ j * y = 0) : y = 0 := by
  induction j generalizing y with
  | zero => simpa using hy
  | succ j ih => exact ih _ (h.nzd _ (by rw [← hy]; ring))

theorem mem_pow_of_pow_mul_mem_pow_add (h : Hyp A I πA) (j : ℕ) : ∀ (N : ℕ) (a : A), πA ^ j * a ∈ I ^ (N + j) → a ∈ I ^ N := by
  induction j with
  | zero => intro N a ha; simpa using ha
  | succ j ih =>
    intro N a ha
    apply ih N a
    apply h.col
    have : πA * (πA ^ j * a) = πA ^ (j + 1) * a := by ring
    rw [this]; exact ha

theorem E_nonempty (h : Hyp A I πA) (y : R) : (E A I πA y).Nonempty := by
  obtain ⟨m, hm⟩ := h.fin y
  exact ⟨_, m, 0, hm, by simp, rfl⟩

theorem E_bdd (h : Hyp A I πA) {y : R} (hy : y ≠ 0) : BddAbove (E A I πA y) := by
  obtain ⟨m0, hm0⟩ := h.fin y
  have ha0 : (⟨_, hm0⟩ : A) ≠ 0 := by
    intro h0
    exact hy (eq_zero_of_uniformizer_pow_mul_eq_zero₂ h m0 y (congrArg Subtype.val h0))
  have : ∃ K, (⟨_, hm0⟩ : A) ∉ I ^ K := by
    by_contra hc
    push Not at hc
    have : (⟨_, hm0⟩ : A) ∈ ⨅ n, I ^ n := Submodule.mem_iInf _ |>.mpr hc
    rw [h.sep] at this
    exact ha0 ((Submodule.mem_bot _).mp this)
  obtain ⟨K, hK⟩ := this
  refine ⟨(K : ℤ) - m0, ?_⟩
  rintro z ⟨m, n, hmn, hI, rfl⟩
  by_contra hlt
  push Not at hlt
  set N := n + m0 - m with hN
  have hNK : K ≤ N := by omega
  apply hK
  apply Ideal.pow_le_pow_right hNK
  apply mem_pow_of_pow_mul_mem_pow_add h m N
  have he : πA ^ m * (⟨_, hm0⟩ : A) = πA ^ m0 * ⟨_, hmn⟩ := by
    apply Subtype.ext; simp only [Subring.coe_mul, SubmonoidClass.coe_pow]; ring
  rw [he, show N + m = m0 + n by omega, pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.memI m0) hI

end PadicSections.G.IdealPowerFiltration

namespace PadicSections.G.IdealPowerFiltration
variable {R : Type} [CommRing R] {A : Subring R} {I : Ideal A} {πA : A}

theorem E_add (h : Hyp A I πA) {x y : R} {z : ℤ} (hx : z ∈ E A I πA x) (hy : z ∈ E A I πA y) :
    z ∈ E A I πA (x + y) := by
  obtain ⟨m, n, hm, hI, hz⟩ := hx
  obtain ⟨m', n', hm', hI', hz'⟩ := hy
  have h1 : (πA : R) ^ (m + m') * (x + y) = (πA : R) ^ m' * ((πA : R) ^ m * x) + (πA : R) ^ m * ((πA : R) ^ m' * y) := by ring
  have h2 : (πA : R) ^ (m + m') * (x + y) ∈ A := by
    rw [h1]; exact A.add_mem (A.mul_mem (A.pow_mem πA.2 _) hm) (A.mul_mem (A.pow_mem πA.2 _) hm')
  refine ⟨m + m', n + m', h2, ?_, by push_cast; omega⟩
  have he : (⟨_, h2⟩ : A) = πA ^ m' * ⟨_, hm⟩ + πA ^ m * ⟨_, hm'⟩ := by
    apply Subtype.ext; simp only [Subring.coe_mul, Subring.coe_add, SubmonoidClass.coe_pow]; ring
  rw [he]
  refine add_mem ?_ ?_
  · rw [add_comm n, pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.memI _) hI
  · rw [show n + m' = m + n' by omega, pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.memI _) hI'

theorem E_mul {x y : R} {a b : ℤ} (hx : a ∈ E A I πA x) (hy : b ∈ E A I πA y) :
    a + b ∈ E A I πA (x * y) := by
  obtain ⟨m, n, hm, hI, rfl⟩ := hx
  obtain ⟨m', n', hm', hI', rfl⟩ := hy
  have h2 : (πA : R) ^ (m + m') * (x * y) ∈ A := by
    rw [show (πA : R) ^ (m + m') * (x * y) = ((πA : R) ^ m * x) * ((πA : R) ^ m' * y) by ring]
    exact A.mul_mem hm hm'
  refine ⟨m + m', n + n', h2, ?_, by push_cast; omega⟩
  have he : (⟨_, h2⟩ : A) = ⟨_, hm⟩ * ⟨_, hm'⟩ := by
    apply Subtype.ext; simp only [Subring.coe_mul]; ring
  rw [he, pow_add]; exact Ideal.mul_mem_mul hI hI'

theorem E_neg {y : R} {z : ℤ} (hy : z ∈ E A I πA y) : z ∈ E A I πA (-y) := by
  obtain ⟨m, n, hm, hI, rfl⟩ := hy
  have h2 : (πA : R) ^ m * (-y) ∈ A := by rw [mul_neg]; exact A.neg_mem hm
  refine ⟨m, n, h2, ?_, rfl⟩
  have he : (⟨_, h2⟩ : A) = -⟨_, hm⟩ := by apply Subtype.ext; simp
  rw [he]; exact neg_mem hI

theorem E_neg_iff {y : R} {z : ℤ} : z ∈ E A I πA (-y) ↔ z ∈ E A I πA y :=
  ⟨fun h => by simpa using E_neg h, E_neg⟩

theorem E_pi_up (h : Hyp A I πA) {y : R} {z : ℤ} (hy : z ∈ E A I πA y) : z + 1 ∈ E A I πA ((πA : R) * y) := by
  obtain ⟨m, n, hm, hI, rfl⟩ := hy
  cases m with
  | zero =>
    have h2 : (πA : R) ^ 0 * ((πA : R) * y) ∈ A := by
      simp only [pow_zero, one_mul] at hm ⊢; exact A.mul_mem πA.2 hm
    refine ⟨0, n + 1, h2, ?_, by push_cast; ring⟩
    have he : (⟨_, h2⟩ : A) = πA * ⟨_, hm⟩ := by apply Subtype.ext; simp
    rw [he, pow_succ']; exact Ideal.mul_mem_mul h.memI hI
  | succ m =>
    have h2 : (πA : R) ^ m * ((πA : R) * y) ∈ A := by
      rw [show (πA : R) ^ m * ((πA : R) * y) = (πA : R) ^ (m + 1) * y by ring]; exact hm
    refine ⟨m, n, h2, ?_, by push_cast; ring⟩
    have he : (⟨_, h2⟩ : A) = ⟨_, hm⟩ := by apply Subtype.ext; simp only; ring
    rw [he]; exact hI

theorem E_pi_down {y : R} {z : ℤ} (hy : z ∈ E A I πA ((πA : R) * y)) : z - 1 ∈ E A I πA y := by
  obtain ⟨m, n, hm, hI, rfl⟩ := hy
  have h2 : (πA : R) ^ (m + 1) * y ∈ A := by
    rw [show (πA : R) ^ (m + 1) * y = (πA : R) ^ m * ((πA : R) * y) by ring]; exact hm
  refine ⟨m + 1, n, h2, ?_, by push_cast; ring⟩
  have he : (⟨_, h2⟩ : A) = ⟨_, hm⟩ := by apply Subtype.ext; simp only; ring
  rw [he]; exact hI

theorem E_A {a : R} (ha : a ∈ A) : (0 : ℤ) ∈ E A I πA a :=
  ⟨0, 0, by simpa using ha, by simp, by simp⟩

theorem natCast_mem_adicExponents_iff_mem_pow (h : Hyp A I πA) (a : A) (n : ℕ) : (n : ℤ) ∈ E A I πA (a : R) ↔ a ∈ I ^ n := by
  constructor
  · rintro ⟨m, n', hm, hI, hz⟩
    apply mem_pow_of_pow_mul_mem_pow_add h m n
    have he : πA ^ m * a = ⟨_, hm⟩ := by apply Subtype.ext; simp
    rw [he, show n + m = n' by omega]; exact hI
  · intro ha
    exact ⟨0, n, by simp, by convert ha using 1; exact Subtype.ext (by simp), by simp⟩

end PadicSections.G.IdealPowerFiltration
