import Mathlib

namespace PadicSections
namespace G

noncomputable def zmodPowEmbedding (l b c : ℕ) (hbc : b ≤ c) : ZMod (l ^ b) →+ ZMod (l ^ c) :=
  ZMod.lift (l ^ b) ⟨zmultiplesHom (ZMod (l ^ c)) ((l : ZMod (l ^ c)) ^ (c - b)), by
    rw [zmultiplesHom_apply, zsmul_eq_mul]
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' hbc]
    exact_mod_cast ZMod.natCast_self (l ^ c)⟩

theorem zmodPowEmbedding_nat (l b c : ℕ) (hbc : b ≤ c) (q : ℕ) :
    zmodPowEmbedding l b c hbc (q : ZMod (l ^ b)) =
      (q : ZMod (l ^ c)) * (l : ZMod (l ^ c)) ^ (c - b) := by
  have : ((q : ℤ) : ZMod (l ^ b)) = (q : ZMod (l ^ b)) := by push_cast; rfl
  rw [← this, zmodPowEmbedding, ZMod.lift_coe]
  simp [zsmul_eq_mul]

theorem zmodPowEmbedding_inj (l b c : ℕ) (hl : 0 < l) (hbc : b ≤ c) :
    Function.Injective (zmodPowEmbedding l b c hbc) := by
  have : NeZero (l ^ b) := ⟨(pow_pos hl b).ne'⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [← ZMod.natCast_zmod_val x, zmodPowEmbedding_nat] at hx
  have h2 : ((x.val * l ^ (c - b) : ℕ) : ZMod (l ^ c)) = 0 := by push_cast; exact hx
  rw [ZMod.natCast_eq_zero_iff] at h2
  have h3 : l ^ c = l ^ (c - b) * l ^ b := by rw [← pow_add, Nat.sub_add_cancel hbc]
  rw [h3, mul_comm x.val] at h2
  have h4 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hl (c - b)) h2
  have h5 := ZMod.val_lt x
  have : x.val = 0 := Nat.eq_zero_of_dvd_of_lt h4 h5
  exact (ZMod.val_eq_zero x).1 this

theorem zmodPowEmbedding_onto (l b c : ℕ) (hl : 0 < l) (hbc : b ≤ c) (y : ZMod (l ^ c))
    (hy : (l ^ b : ℕ) • y = 0) : ∃ x, zmodPowEmbedding l b c hbc x = y := by
  have : NeZero (l ^ c) := ⟨(pow_pos hl c).ne'⟩
  have h1 : ((l ^ b * y.val : ℕ) : ZMod (l ^ c)) = 0 := by
    rw [nsmul_eq_mul] at hy
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact_mod_cast hy
  rw [ZMod.natCast_eq_zero_iff] at h1
  have h3 : l ^ c = l ^ b * l ^ (c - b) := by rw [← pow_add, Nat.add_sub_cancel' hbc]
  have h1' : l ^ b * l ^ (c - b) ∣ l ^ b * y.val := by rw [← h3]; exact h1
  obtain ⟨q, hq⟩ := Nat.dvd_of_mul_dvd_mul_left (pow_pos hl b) h1'
  refine ⟨(q : ZMod (l ^ b)), ?_⟩
  rw [zmodPowEmbedding_nat, ← ZMod.natCast_zmod_val y, hq]
  push_cast
  ring

end G
end PadicSections
