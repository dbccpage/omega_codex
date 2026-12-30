import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WithLevel.InducedTraces
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FrobeniusElements.Density

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open FunctionFieldLFunctionRoots

theorem etOrd_holds : EtOrd := by
  intro l _ ka K _ _ _ _ hK pi M ch et hG g
  obtain ⟨p, hpc⟩ := CharP.exists ka
  have hp : p.Prime := by
    rcases CharP.char_is_prime_or_zero ka p with h | h
    · exact h
    · exact absurd h (CharP.char_ne_zero_of_finite ka p)
  obtain ⟨x, hx, ph, hph, hs⟩ := cFDenL_holds p hp ka K hK et.ker hG.1 g M
  have h1 : et g = et ph := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hs
    exact hs
  rw [h1, hG.2.2 x hx ph hph, ← MonoidHom.pow_apply, pow_orderOf_eq_one, MonoidHom.one_apply]

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
