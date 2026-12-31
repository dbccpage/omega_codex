import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.Statements
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.Defs

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Polynomial IntermediateField

theorem constantExtensionSubfield_forall_isSeparable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    ∀ z ∈ constantExtensionSubfield p K, IsSeparable K z := by
  intro z hz
  have hle : constantExtensionSubfield p K ≤ (separableClosure K (HE.Cl K)).toSubfield := by
    refine Subfield.closure_le.2 ?_
    rintro x (⟨a, rfl⟩ | hx)
    · exact (separableClosure K (HE.Cl K)).algebraMap_mem a
    · have h2 : ClosureConstantField (K := K) p ≤ (separableClosure K (HE.Cl K)).toSubfield := by
        refine Subfield.closure_le.2 ?_
        rintro y ⟨n, hn, hy⟩
        refine mem_separableClosure_iff.2 ?_
        have hdvd : p ∣ p ^ n := dvd_pow_self p (by omega)
        have hsep := galois_poly_separable (K := K) p (p ^ n) hdvd
        refine hsep.of_dvd (minpoly.dvd K y ?_)
        simp only [map_sub, map_pow, Polynomial.aeval_X, hy, sub_self]
      exact h2 hx
  exact mem_separableClosure_iff.1 (hle hz)

end FunctionFieldLFunctionRoots
end G
end PadicSections
