import Gln.AnabelianGeometry.Foundations.Curves.FunctionFibres.ManyReducedFibres

namespace PadicSections
namespace G

theorem sub_algebraMap_pow_ringChar_pow_for_frobenius {R S : Type} [Field R] [Field S] [Algebra R S] (p n : ℕ) (hp : p = ringChar R)
    (hq : p ^ n ≠ 0) (x : S) (y : R) :
    (x - algebraMap R S y) ^ (p ^ n) = x ^ (p ^ n) - algebraMap R S (y ^ (p ^ n)) := by
  by_cases h0 : p = 0
  · subst h0
    have hn : n = 0 := by
      by_contra hn
      exact hq (zero_pow hn)
    subst hn
    simp
  · have : CharP R p := hp ▸ ringChar.charP R
    have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero R p).resolve_right h0⟩
    have : CharP S p := charP_of_injective_algebraMap (algebraMap R S).injective p
    rw [sub_pow_char_pow, map_pow]

end G
end PadicSections
