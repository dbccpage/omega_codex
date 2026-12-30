import Gln.ForMathlib.Compatibility02.Lemmas

def IsUnitIn {F S : Type*} [Field F] [SetLike S F] (A : S) (x : F) : Prop :=
  x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A

namespace IsUnitIn

variable {F S : Type*} [Field F] [SetLike S F] {A : S} {x y : F}

theorem mono {S' : Type*} [SetLike S' F] {B : S'} (hx : IsUnitIn A x) (hAB : (A : Set F) ⊆ B) :
    IsUnitIn B x := by
  obtain ⟨ne_zero, mem, inv_mem⟩ := hx
  exact ⟨ne_zero, hAB mem, hAB inv_mem⟩

theorem ne_zero (hx : IsUnitIn A x) : x ≠ 0 := hx.1

theorem mem (hx : IsUnitIn A x) : x ∈ A := hx.2.1

theorem inv_mem (hx : IsUnitIn A x) : x⁻¹ ∈ A := hx.2.2

theorem inv (hx : IsUnitIn A x) : IsUnitIn A x⁻¹ :=
  ⟨inv_ne_zero hx.ne_zero, hx.inv_mem, by simpa using hx.mem⟩

theorem valuation_eq_one (hx : IsUnitIn A x) {U : ValuationSubring F} (hU : (A : Set F) ⊆ U) :
    U.valuation x = 1 := by
  refine le_antisymm ((U.valuation_le_one_iff x).2 (hU hx.mem)) ?_
  exact (U.valuation.one_le_val_iff hx.ne_zero).2 ((U.valuation_le_one_iff _).2 (hU hx.inv_mem))

variable [SubmonoidClass S F]

theorem one : IsUnitIn A (1 : F) := ⟨one_ne_zero, one_mem A, by simp⟩

theorem mul (hx : IsUnitIn A x) (hy : IsUnitIn A y) : IsUnitIn A (x * y) :=
  ⟨mul_ne_zero hx.ne_zero hy.ne_zero, mul_mem hx.mem hy.mem,
    mul_inv x y ▸ mul_mem hx.inv_mem hy.inv_mem⟩

theorem div (hx : IsUnitIn A x) (hy : IsUnitIn A y) : IsUnitIn A (x / y) :=
  div_eq_mul_inv x y ▸ hx.mul hy.inv

theorem pow (hx : IsUnitIn A x) (n : ℕ) : IsUnitIn A (x ^ n) :=
  ⟨pow_ne_zero n hx.ne_zero, pow_mem hx.mem n, inv_pow x n ▸ pow_mem hx.inv_mem n⟩

theorem mul_iff_left (hy : IsUnitIn A y) : IsUnitIn A (x * y) ↔ IsUnitIn A x :=
  ⟨fun hxy ↦ by simpa [hy.ne_zero] using hxy.div hy, fun hx ↦ hx.mul hy⟩

theorem mul_iff (hx : x ∈ A) (hy : y ∈ A) : IsUnitIn A (x * y) ↔ IsUnitIn A x ∧ IsUnitIn A y := by
  refine ⟨fun hxy ↦ ?_, fun ⟨hx, hy⟩ ↦ hx.mul hy⟩
  obtain ⟨hx₀, hy₀⟩ := mul_ne_zero_iff.mp hxy.ne_zero
  have unit : IsUnitIn A y := ⟨hy₀, hy, by simpa [hx₀] using mul_mem hxy.inv_mem hx⟩
  exact ⟨unit.mul_iff_left.mp hxy, unit⟩

end IsUnitIn

variable {F S : Type*} [Field F] [SetLike S F] [SubmonoidClass S F] {A : S} {a : A}

theorem IsUnit.isUnitIn (ha : IsUnit a) : IsUnitIn A (a : F) := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have hab : (a : F) * b = 1 := congrArg Subtype.val hb
  have inv_mem : (a : F)⁻¹ ∈ A := inv_eq_of_mul_eq_one_right hab ▸ b.2
  exact ⟨left_ne_zero_of_mul_eq_one hab, a.2, inv_mem⟩

theorem isUnitIn_iff_isUnit : IsUnitIn A (a : F) ↔ IsUnit a :=
  ⟨fun ha ↦ .of_mul_eq_one ⟨_, ha.inv_mem⟩ (Subtype.ext (mul_inv_cancel₀ ha.ne_zero)),
    IsUnit.isUnitIn⟩
