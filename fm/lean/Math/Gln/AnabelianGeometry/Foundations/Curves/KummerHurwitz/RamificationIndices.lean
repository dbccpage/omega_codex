import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.FibreCard
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.Orders

namespace PadicSections
namespace G

open B

theorem pow_ne_of_finrank_eq_prime {k F E : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field E]
    [Algebra F E] [Algebra k E] [IsScalarTower k F E] {l : ℕ} (hl : l.Prime) (hlk : (l : k) ≠ 0)
    {f : F} {y : E} (hy : y ^ l = algebraMap F E f) (hadj : IntermediateField.adjoin F {y} = ⊤)
    (hrk : Module.finrank F E = l) : ∀ b : F, b ^ l ≠ f := by
  intro b hb
  have hyF : y ∈ Set.range (algebraMap F E) := by
    by_cases hb0 : b = 0
    · subst hb0
      rw [zero_pow hl.ne_zero] at hb
      subst hb
      rw [map_zero] at hy
      exact ⟨0, by rw [map_zero, pow_eq_zero_iff hl.ne_zero |>.1 hy]⟩
    · obtain ⟨ze, hze⟩ := exists_isPrimitiveRoot_of_natCast_ne_zero₂ (k := k) hlk
      have hzE : IsPrimitiveRoot (algebraMap k E ze) l := hze.map_of_injective (algebraMap k E).injective
      have hbE : algebraMap F E b ≠ 0 := (map_ne_zero _).2 hb0
      have h1 : (y / algebraMap F E b) ^ l = 1 := by
        rw [div_pow, hy, ← hb, map_pow, div_self (pow_ne_zero _ hbE)]
      have : NeZero l := ⟨hl.ne_zero⟩
      obtain ⟨i, -, hi⟩ := hzE.eq_pow_of_pow_eq_one h1
      refine ⟨algebraMap k F ze ^ i * b, ?_⟩
      rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply, hi, div_mul_cancel₀ _ hbE]
  obtain ⟨a, ha⟩ := hyF
  have hbot : IntermediateField.adjoin F {y} = ⊥ := by
    rw [IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot]; exact ⟨a, ha⟩
  have h1 : Module.finrank F E = 1 := by
    rw [← IntermediateField.finrank_top', ← hadj, hbot, IntermediateField.finrank_bot]
  rw [hrk] at h1
  exact hl.one_lt.ne' h1

end G
end PadicSections
