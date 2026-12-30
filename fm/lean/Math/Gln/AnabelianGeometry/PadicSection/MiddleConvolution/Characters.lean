import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution

variable {G A : Type} [Group G] [TopologicalSpace G] [AddCommGroup A] [TopologicalSpace A]

structure IsCharacterOn (H : Subgroup G) (χ : G → A) : Prop where
  continuousOn : ContinuousOn χ H
  map_mul {a b : G} : a ∈ H → b ∈ H → χ (a * b) = χ a + χ b

namespace IsCharacterOn
variable {H K : Subgroup G} {χ : G → A} {a b : G} (h : IsCharacterOn H χ)
include h

theorem mono (hK : K ≤ H) : IsCharacterOn K χ :=
  ⟨h.continuousOn.mono hK, fun ha hb => h.map_mul (hK ha) (hK hb)⟩

theorem map_one : χ 1 = 0 := by simpa using h.map_mul H.one_mem H.one_mem

theorem map_inv (ha : a ∈ H) : χ a⁻¹ = -χ a :=
  eq_neg_of_add_eq_zero_left <| by rw [← h.map_mul (H.inv_mem ha) ha, inv_mul_cancel, h.map_one]

theorem map_pow (ha : a ∈ H) (n : ℕ) : χ (a ^ n) = n • χ a := by
  induction n with
  | zero => simp [h.map_one]
  | succ n ih => rw [pow_succ, h.map_mul (H.pow_mem ha n) ha, ih, succ_nsmul]

theorem map_conj (ha : a ∈ H) (hb : b ∈ H) : χ (a * b * a⁻¹) = χ b := by
  simp [h.map_mul (H.mul_mem ha hb) (H.inv_mem ha), h.map_mul ha hb, h.map_inv ha]

def ker : Subgroup G where
  carrier := {a | a ∈ H ∧ χ a = 0}
  one_mem' := ⟨H.one_mem, h.map_one⟩
  mul_mem' ha hb := ⟨H.mul_mem ha.1 hb.1, by rw [h.map_mul ha.1 hb.1, ha.2, hb.2, add_zero]⟩
  inv_mem' ha := ⟨H.inv_mem ha.1, by rw [h.map_inv ha.1, ha.2, neg_zero]⟩

@[simp] theorem mem_ker : a ∈ h.ker ↔ a ∈ H ∧ χ a = 0 := Iff.rfl

theorem isClosed_ker [T1Space A] (hH : IsClosed (H : Set G)) : IsClosed (h.ker : Set G) :=
  h.continuousOn.preimage_isClosed_of_isClosed hH (isClosed_singleton (x := 0))

end IsCharacterOn

def characters (l : ℕ) [Fact l.Prime] (H : Subgroup G) (I : Set G) : Submodule ℚ_[l] (G → ℚ_[l]) where
  carrier := {c | IsCharacterOn H c ∧ (∀ a ∉ H, c a = 0) ∧ ∀ a ∈ I, c a = 0}
  zero_mem' := ⟨⟨continuousOn_const, by simp⟩, by simp, by simp⟩
  add_mem' hc hd := ⟨⟨hc.1.1.add hd.1.1, fun ha hb => by
    simp [hc.1.map_mul ha hb, hd.1.map_mul ha hb, add_add_add_comm]⟩,
    fun a h => by simp [hc.2.1 a h, hd.2.1 a h], fun a h => by simp [hc.2.2 a h, hd.2.2 a h]⟩
  smul_mem' r _ hc := ⟨⟨hc.1.1.const_smul r, fun ha hb => by simp [hc.1.map_mul ha hb, mul_add]⟩,
    fun a h => by simp [hc.2.1 a h], fun a h => by simp [hc.2.2 a h]⟩

end MainClauses.AnabelianReciprocity.PadicSection.Convolution
