import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FlatnessCriterion

open TensorProduct

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem exists_eq_pow_mul_unit_of_nilpotent_generator (t : R) (κ : ℕ) (ht : t ^ κ = 0)
    (hmax : ∀ b : R, b ∉ Ideal.span {t} → IsUnit b) (b : R) (hb : b ≠ 0) :
    ∃ i c, IsUnit c ∧ b = t ^ i * c := by
  classical
  have hex : ∃ j, b ∉ Ideal.span {t ^ j} := ⟨κ, by
    rw [ht, Ideal.mem_span_singleton]
    intro h
    exact hb (zero_dvd_iff.mp h)⟩
  let j := Nat.find hex
  have hj : b ∉ Ideal.span {t ^ j} := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro h
    apply hj
    rw [h, pow_zero, Ideal.span_singleton_one]
    exact Submodule.mem_top
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hbi : b ∈ Ideal.span {t ^ i} := by
    by_contra h
    have := Nat.find_min' hex h
    omega
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hbi
  refine ⟨i, c, hmax c ?_, by rw [← hc, mul_comm]⟩
  intro hct
  apply hj
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hct
  rw [hi, Ideal.mem_span_singleton']
  exact ⟨d, by rw [← hc, ← hd, pow_succ]; ring⟩

theorem ideal_eq_bot_or_span_pow_of_nilpotent_generator (t : R) (κ : ℕ) (ht : t ^ κ = 0)
    (hmax : ∀ b : R, b ∉ Ideal.span {t} → IsUnit b) (I : Ideal R) :
    I = ⊥ ∨ ∃ i, I = Ideal.span {t ^ i} := by
  classical
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  obtain ⟨b, hbI, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hex : ∃ i, t ^ i ∈ I := by
    obtain ⟨i, c, hc, rfl⟩ := exists_eq_pow_mul_unit_of_nilpotent_generator t κ ht hmax b hb0
    refine ⟨i, ?_⟩
    have := I.mul_mem_right (↑hc.unit⁻¹) hbI
    rwa [mul_assoc, IsUnit.mul_val_inv, mul_one] at this
  let i := Nat.find hex
  refine ⟨i, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr (Nat.find_spec hex))⟩
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0]; exact Submodule.zero_mem _
  obtain ⟨j, c, hc, rfl⟩ := exists_eq_pow_mul_unit_of_nilpotent_generator t κ ht hmax x hx0
  have htj : t ^ j ∈ I := by
    have := I.mul_mem_right (↑hc.unit⁻¹) hx
    rwa [mul_assoc, IsUnit.mul_val_inv, mul_one] at this
  have hij : i ≤ j := Nat.find_min' hex htj
  rw [Ideal.mem_span_singleton']
  exact ⟨t ^ (j - i) * c, by rw [mul_comm (t ^ (j - i)), mul_assoc, ← pow_add,
    Nat.sub_add_cancel hij, mul_comm]⟩

theorem injective_tensor_span_singleton_lsmul (r : R) (hr : ∀ m : M, r • m = 0 → ∃ s m', s * r = 0 ∧ m = s • m') :
    Function.Injective (TensorProduct.lift ((LinearMap.lsmul R M).comp
      (Ideal.span {r} : Ideal R).subtype)) := by
  have hrI : r ∈ (Ideal.span {r} : Ideal R) := Ideal.mem_span_singleton_self r
  have key : ∀ x : (Ideal.span {r} : Ideal R) ⊗[R] M, ∃ m : M,
      x = (⟨r, hrI⟩ : Ideal.span {r}) ⊗ₜ m := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [tmul_zero]⟩
    | tmul a m =>
      obtain ⟨a, ha⟩ := a
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      refine ⟨c • m, ?_⟩
      rw [← smul_tmul]
      congr 1
    | add x y hx' hy' =>
      obtain ⟨m1, rfl⟩ := hx'
      obtain ⟨m2, rfl⟩ := hy'
      exact ⟨m1 + m2, by rw [tmul_add]⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨m, rfl⟩ := key x
  rw [TensorProduct.lift.tmul] at hx
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.lsmul_apply] at hx
  obtain ⟨s, m', hs, rfl⟩ := hr m hx
  rw [← smul_tmul]
  have : s • (⟨r, hrI⟩ : Ideal.span {r}) = 0 := by
    ext
    simp [smul_eq_mul, hs]
  rw [this, zero_tmul]

theorem flat_of_pow_smul_eq_zero_divisible (t : R) (κ : ℕ) (ht : t ^ κ = 0)
    (hmax : ∀ b : R, b ∉ Ideal.span {t} → IsUnit b)
    (hM : ∀ i (m : M), t ^ i • m = 0 → ∃ m', m = t ^ (κ - i) • m') : Module.Flat R M := by
  rw [Module.Flat.iff_lift_lsmul_comp_subtype_injective]
  intro I _
  rcases ideal_eq_bot_or_span_pow_of_nilpotent_generator t κ ht hmax I with rfl | ⟨i, rfl⟩
  · rw [show (⊥ : Ideal R) = Ideal.span {0} from (Ideal.span_singleton_eq_bot.mpr rfl).symm]
    apply injective_tensor_span_singleton_lsmul 0
    intro m _
    exact ⟨1, m, by simp, by simp⟩
  · apply injective_tensor_span_singleton_lsmul (t ^ i)
    intro m hm
    obtain ⟨m', hm'⟩ := hM i m hm
    refine ⟨t ^ (κ - i), m', ?_, hm'⟩
    rw [← pow_add]
    have : κ - i + i = κ + (i - κ) := by omega
    rw [this, pow_add, ht, zero_mul]

end FlatnessCriterion
end Hzk
end G
end PadicSections
