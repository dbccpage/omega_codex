import Gln.AbelianVarieties.ThetaFunctions.Galois.TorsionDefs
import Gln.AbelianVarieties.ThetaFunctions.Ramification.Part01

namespace Five.PrimeOfPlace₂

open NumberField IntermediateField ArithmeticLemmas
variable {p : ℕ} [hp : Fact p.Prime] {e : Qb →+* PadicAlgCl p}

variable (e) in
def big : Ideal (𝓞 Qb) where
  carrier := {x | ‖e x‖ < 1}
  add_mem' := fun {a b} ha hb => by
    change ‖e ((a + b : 𝓞 Qb) : Qb)‖ < 1
    push_cast
    rw [map_add]
    exact add_lt ha hb
  zero_mem' := by simp
  smul_mem' := fun a b hb => by
    change ‖e ((a * b : 𝓞 Qb) : Qb)‖ < 1
    push_cast
    rw [map_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (int_le e a) (norm_nonneg _) hb

instance : (big e).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun h => ?_, fun {a b} h => ?_⟩
  · have : ‖e ((1 : 𝓞 Qb) : Qb)‖ < 1 := h
    simp at this
  · have h1 : ‖e ((a * b : 𝓞 Qb) : Qb)‖ < 1 := h
    push_cast at h1
    rw [map_mul, norm_mul] at h1
    by_contra h2
    have ⟨h3, h4⟩ := not_or.1 h2
    exact absurd h1 (not_lt.2 (one_le_mul_of_one_le_of_one_le (not_lt.1 h3) (not_lt.1 h4)))

end Five.PrimeOfPlace₂
