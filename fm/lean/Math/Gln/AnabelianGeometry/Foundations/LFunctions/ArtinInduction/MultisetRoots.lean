import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def multisetNthRoots {F : Type} [Field F] (r : ℕ) (B : Multiset F) : Multiset F :=
  B.bind fun b => Polynomial.nthRoots r b

theorem multisetNthRoots_nthRoots_sum {F : Type} [Field F] {r : ℕ} {ζ : F} (hζ : IsPrimitiveRoot ζ r)
    (hr : 0 < r) {α b : F} (hα : α ^ r = b) (m : ℕ) :
    ((Polynomial.nthRoots r b).map fun c => c ^ m).sum =
      if r ∣ m then (r : F) * b ^ (m / r) else 0 := by
  rw [hζ.nthRoots_eq hα, Multiset.map_map]
  have h1 : ∀ j : ℕ, (fun c : F => c ^ m) ((fun i : ℕ => ζ ^ i * α) j) = α ^ m * (ζ ^ m) ^ j := by
    intro j; simp only [mul_pow, ← pow_mul]; ring
  simp only [Function.comp_def, h1]
  rw [Multiset.sum_map_mul_left, ← Finset.range_val, ← Finset.sum_eq_multiset_sum]
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    have hz : ζ ^ (r * k) = 1 := by rw [pow_mul, hζ.pow_eq_one, one_pow]
    simp [hz, Nat.mul_div_cancel_left k hr, ← hα, ← pow_mul, mul_comm]
  · have hne : ζ ^ m ≠ 1 := fun h => hd (hζ.dvd_of_pow_eq_one m h)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm m r, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div, mul_zero]

theorem multisetNthRoots_prim {F : Type} [Field F] [IsAlgClosed F] [CharZero F] {r : ℕ} (hr : 0 < r) :
    ∃ ζ : F, IsPrimitiveRoot ζ r := by
  have : NeZero (r : F) := ⟨Nat.cast_ne_zero.mpr hr.ne'⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot F r

theorem multisetNthRoots_ps {F : Type} [Field F] [IsAlgClosed F] [CharZero F] {r : ℕ} (hr : 0 < r)
    (B : Multiset F) (m : ℕ) :
    ps (multisetNthRoots r B) m = if r ∣ m then (r : F) * ps B (m / r) else 0 := by
  obtain ⟨ζ, hζ⟩ := multisetNthRoots_prim (F := F) hr
  have key : ∀ b : F, ((Polynomial.nthRoots r b).map fun c => c ^ m).sum =
      if r ∣ m then (r : F) * b ^ (m / r) else 0 := fun b => by
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq b hr
    exact multisetNthRoots_nthRoots_sum hζ hr hα m
  unfold ps multisetNthRoots
  rw [Multiset.map_bind, Multiset.sum_bind]
  simp only [key]
  split_ifs with hd
  · rw [Multiset.sum_map_mul_left]
  · simp

theorem multisetNthRoots_card {F : Type} [Field F] [IsAlgClosed F] [CharZero F] {r : ℕ} (hr : 0 < r)
    (B : Multiset F) : Multiset.card (multisetNthRoots r B) = r * Multiset.card B := by
  obtain ⟨ζ, hζ⟩ := multisetNthRoots_prim (F := F) hr
  unfold multisetNthRoots
  rw [Multiset.card_bind]
  have : ∀ b : F, Multiset.card (Polynomial.nthRoots r b) = r := fun b => by
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq b hr
    rw [hζ.nthRoots_eq hα]; simp
  simp [this, mul_comm]

theorem multisetNthRoots_mem {F : Type} [Field F] {r : ℕ} (hr : 0 < r) {B : Multiset F} {c : F}
    (h : c ∈ multisetNthRoots r B) : ∃ b ∈ B, c ^ r = b := by
  unfold multisetNthRoots at h
  obtain ⟨b, hb, hc⟩ := Multiset.mem_bind.mp h
  exact ⟨b, hb, (Polynomial.mem_nthRoots hr).mp hc⟩

theorem multisetNthRoots_map_div {F : Type} [Field F] [IsAlgClosed F] [CharZero F] {r : ℕ} (hr : 0 < r)
    (q : F) (B : Multiset F) :
    multisetNthRoots r (B.map fun b => q ^ r / b) = (multisetNthRoots r B).map fun c => q / c := by
  obtain ⟨ζ, hζ⟩ := multisetNthRoots_prim (F := F) hr
  unfold multisetNthRoots
  rw [Multiset.bind_map, Multiset.map_bind]
  congr 1; funext b
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq b hr
  have hα' : (q / α) ^ r = q ^ r / b := by rw [div_pow, hα]
  rw [hζ.inv.nthRoots_eq hα', hζ.nthRoots_eq hα, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro j _
  simp only [Function.comp_apply, inv_pow]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

theorem multisetNthRoots_prod_sq {F : Type} [Field F] [IsAlgClosed F] [CharZero F] {r : ℕ} (hr : 0 < r)
    (B : Multiset F) : (multisetNthRoots r B).prod ^ 2 = B.prod ^ 2 := by
  obtain ⟨ζ, hζ⟩ := multisetNthRoots_prim (F := F) hr
  unfold multisetNthRoots
  rw [Multiset.prod_bind, ← Multiset.prod_map_pow]
  rw [show B.prod ^ 2 = (B.map fun b => b ^ 2).prod by rw [Multiset.prod_map_pow, Multiset.map_id']]
  congr 1
  apply Multiset.map_congr rfl
  intro b _
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq b hr
  rw [hζ.nthRoots_eq hα, ← Finset.range_val, ← Finset.prod_eq_multiset_prod]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum,
    mul_pow, ← pow_mul, ← pow_mul, Finset.sum_range_id_mul_two, ← hα]
  have : ζ ^ (r * (r - 1)) = 1 := by rw [pow_mul, hζ.pow_eq_one, one_pow]
  rw [this, one_mul, ← pow_mul, mul_comm]

theorem multisetNthRoots_norm {F : Type} [NormedField F] {r : ℕ} (hr : 0 < r) {B : Multiset F}
    (hB : ∀ b ∈ B, ‖b‖ = 1) {c : F} (h : c ∈ multisetNthRoots r B) : ‖c‖ = 1 := by
  obtain ⟨b, hb, hc⟩ := multisetNthRoots_mem hr h
  have h1 : ‖c‖ ^ r = 1 := by rw [← norm_pow, hc, hB b hb]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) hr.ne').mp h1

end FunctionFieldLFunctionRoots
end G
end PadicSections
