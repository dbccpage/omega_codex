import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.AnnihilatingFunctional

namespace PadicSections.G.ThetaVarieties

open PadicSections.G.ThirdDifferenceOperator PadicSections.G.NormalForm₂ PadicSections.G.AnnihilatingFunctional

theorem quadraticProductRelation_holds : QuadraticProductRelation := by
  intro Ω _ r Q hQ ν hν
  let f : (Fin r → ℤ) → Additive Ωˣ := fun v => Additive.ofMul (Q v)
  have hf : T3 f := by
    intro x a b c
    simp only [d3, f]
    rw [← ofMul_mul, ← ofMul_mul, ← ofMul_mul, ← ofMul_mul, ← ofMul_mul, ← ofMul_mul, hQ x a b c,
      sub_self]
  apply Additive.ofMul.injective
  rw [ofMul_one]
  have h1 : Additive.ofMul (ν.prod fun v n => Q v ^ n) = Lν ν f := by
    unfold Finsupp.prod Lν; rw [ofMul_prod]; simp only [ofMul_zpow, f]
  have h2 : Lν ν f = Lν ν (QuadraticNormalForm (f 0) (fun i => f (ee i) - f 0) (fun i => BB f (ee i) (ee i))
      (fun j i => BB f (ee j) (ee i))) := by
    unfold Lν; exact Finset.sum_congr rfl fun v _ => by rw [← rep hf v]
  rw [h1, h2, functional_quadraticNormalForm_eq_zero hν]

end PadicSections.G.ThetaVarieties
