import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.NormDivisor
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairing.DivisorValues
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Basic

namespace PadicSections
namespace K

open B V

theorem isValue_finset_prod {K E ι : Type} [Field K] [Field E] [Algebra K E] (V : HPlace K E)
    (g : ι → E) (a : ι → K) (s : Finset ι) (h : ∀ i ∈ s, IsValueAtPlace V (g i) (a i) ∧ a i ≠ 0) :
    IsValueAtPlace V (∏ i ∈ s, g i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsValueAtPlace]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, mul_comm (g j), mul_comm (a j)]
    have hjv := h j (Finset.mem_insert_self j s)
    exact ClPairV_isval_mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) hjv.1
      (valuation_eq_one_of_value_ne_zero₆ hjv.1 hjv.2)

theorem ClPerfEvN_back {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'] (τ : F' ≃ₐ[F] F') (W : HPlace k F') :
    HPlace.push (ConstantPreservingAut₄ (k := k) τ) (HPlace.push (ConstantPreservingAut₄ (k := k) τ⁻¹) W) = W := by
  apply Subtype.ext
  ext x
  rw [ClPerfFib_mem, ClPerfFib_mem]
  simp [AlgEquiv.aut_inv]

end K
end PadicSections
