import Mathlib

namespace PadicSections
namespace G

section SumZeroVectors

variable (ι : Type) [Fintype ι] (n : ℕ)

def coordinateSumHom : (ι → ZMod n) →+ ZMod n where
  toFun v := ∑ i, v i
  map_zero' := by simp
  map_add' v w := by simp [Finset.sum_add_distrib]

theorem coordinateSumHom_apply (v : ι → ZMod n) : coordinateSumHom ι n v = ∑ i, v i := rfl

theorem card_ker_coordinateSumHom (hn : 1 ≤ n) :
    Nat.card (coordinateSumHom ι n).ker = n ^ (Fintype.card ι - 1) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have h0 : Fintype.card ι = 0 := Fintype.card_eq_zero
    rw [h0, Nat.zero_sub, pow_zero, Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, ⟨⟨0, (coordinateSumHom ι n).ker.zero_mem⟩⟩⟩
  · have hsurj : Function.Surjective (coordinateSumHom ι n) := fun c =>
      ⟨Pi.single i₀ c, by rw [coordinateSumHom_apply]; simp⟩
    have h1 := AddSubgroup.card_mul_index (coordinateSumHom ι n).ker
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top,
      Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := ι)] at h1
    have : Nonempty ι := ⟨i₀⟩
    have hc : 1 ≤ Fintype.card ι := Fintype.card_pos
    have h2 : n ^ Fintype.card ι = n ^ (Fintype.card ι - 1) * n := by
      rw [← pow_succ]; congr 1; omega
    rw [h2] at h1
    exact Nat.eq_of_mul_eq_mul_right (by omega) h1

end SumZeroVectors

end G
end PadicSections
