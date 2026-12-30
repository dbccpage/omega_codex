import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Statements
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Averaging
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.AutomorphismOnForms

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem component_regular_of_regular_form : RegularFormComponentsRegular := by
  intro p l a k F E₁ E _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ hl hlp _ _ _ _ c _ f _ _ ζ hζ σ hs hσF
    hσy θ G hsum j hj
  have hn : (((l ^ a : ℕ) : ℕ) : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h)).symm
  refine eigenComponent_mem_of_sum_mem hζ hn (FormActionLinearMap σ hs) (holo k E) (formActionLinearMap_mem_holo σ hs)
    (fun j => c.y ^ j • pull E (pull E₁ (G j • θ))) ?_ hsum j hj
  intro i
  show FormActionLinearMap σ hs (c.y ^ i • pull E (pull E₁ (G i • θ))) = _
  rw [formActionLinearMap_smul, formActionLinearMap_pull_pull σ hs hσF, map_pow, hσy, mul_pow, ← map_pow, mul_smul,
    algebraMap_smul]

end G
end PadicSections
