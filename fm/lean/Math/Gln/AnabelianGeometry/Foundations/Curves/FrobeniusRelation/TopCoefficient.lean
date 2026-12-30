import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusRelation.IteratedDerivation

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem derivation_iterate_char_eq_zero_of_pBasis (p : ℕ) [Fact p.Prime] [CharP F p] (D : Derivation k F F) (t : F)
    (hDt : D t = 1) (f : F) (u : Fin p → F) (hf : IsPBasisExpansion p t f u) : (⇑D)^[p] f = 0 := by
  rw [hf, derivation_iterate_sum₂]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [iter_mon D t _ hDt (derivation_pow_char_eq_zero₂ p D (u s)),
    Nat.descFactorial_eq_zero_iff_lt.mpr s.2]
  simp

theorem derivation_iterate_eq_neg_top_coeff_pow (p : ℕ) [Fact p.Prime] [CharP F p] (D : Derivation k F F) (t : F)
    (hDt : D t = 1) (f : F) (u : Fin p → F) (hf : IsPBasisExpansion p t f u) (j : Fin p) (hj : (j : ℕ) = p - 1) :
    (⇑D)^[p - 1] f = -(u j ^ p) := by
  rw [hf, derivation_iterate_sum₂, Finset.sum_eq_single j]
  · rw [iter_mon D t _ hDt (derivation_pow_char_eq_zero₂ p D (u j)), hj, Nat.descFactorial_self,
      Nat.sub_self, pow_zero, mul_one]
    have hw : (((p - 1).factorial : ℕ) : F) = -1 := by
      have h2 := congrArg (ZMod.castHom (dvd_refl p) F) (ZMod.wilsons_lemma (p := p))
      rwa [map_natCast, map_neg, map_one] at h2
    rw [hw]; ring
  · intro s _ hs
    rw [iter_mon D t _ hDt (derivation_pow_char_eq_zero₂ p D (u s)),
      Nat.descFactorial_eq_zero_iff_lt.mpr]
    · simp
    · have h1 : (s : ℕ) ≠ p - 1 := fun h => hs (Fin.ext (h.trans hj.symm))
      have := s.2
      omega
  · simp

end G
end PadicSections
