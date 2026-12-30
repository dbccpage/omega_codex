import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.AlgebraicNumbersStatements

namespace PadicSections
namespace K

theorem RC0Card_main : AlgebraicOverRatCardLeContinuum := by
  intro k _ hQ
  have : CharZero k := hQ.1
  have halg : Algebra.IsAlgebraic ℤ k := ⟨fun x => by
    obtain ⟨n, hn, hi⟩ := hQ.2 x
    have hi' : IsIntegral ℤ ((n : ℤ) • x) := by
      rw [zsmul_eq_mul]; exact_mod_cast hi
    exact IsAlgebraic.of_smul_isIntegral (by
      rw [isNilpotent_iff_eq_zero]; exact_mod_cast hn.ne') hi'⟩
  calc Cardinal.mk k ≤ max (Cardinal.mk ℤ) Cardinal.aleph0 :=
        Algebra.IsAlgebraic.cardinalMk_le_max ℤ k
    _ = Cardinal.aleph0 := by simp
    _ ≤ Cardinal.continuum := Cardinal.aleph0_le_continuum

end K
end PadicSections
