import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityPrimePower.GeometricGenerator

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem divisorProd_stepA {p : ℕ} {ka K : Type} [Field ka] [Field K] [Algebra ka K] {G : Type}
    [CommGroup G]
    (c : (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)) → G)
    (D : B.HDiv ka K)
    (T : B.HPlace ka K → Finset (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)))
    (hT : ∀ x ∈ D.support, ∀ P, P ∈ T x ↔ constantExtensionPlaceOver x P.1)
    (E : letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HDiv (ClosureConstantField (K := K) p) (constantExtensionSubfield p K))
    (hEsupp : ∀ P ∈ E.support, ∃ x ∈ D.support, P ∈ T x)
    (hEval : ∀ x ∈ D.support, ∀ P ∈ T x, E P = D x) :
    ∏ x ∈ D.support, (∏ P ∈ T x, c P) ^ D x = divisorProdPow c E := by
  have hdisj : (D.support : Set (B.HPlace ka K)).PairwiseDisjoint T := by
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro P hPx hPy
    apply hxy
    apply Subtype.ext
    ext a
    exact ((hT x hx P).1 hPx a).symm.trans ((hT y hy P).1 hPy a)
  have h1 : ∀ x ∈ D.support, (∏ P ∈ T x, c P) ^ D x = ∏ P ∈ T x, c P ^ E P := by
    intro x hx
    rw [← Finset.prod_zpow]
    exact Finset.prod_congr rfl fun P hP => by rw [hEval x hx P hP]
  rw [Finset.prod_congr rfl h1, ← Finset.prod_biUnion hdisj, divisorProdPow_eq]
  symm
  refine Finset.prod_subset (fun P hP => ?_) (fun P _ hP => ?_)
  · obtain ⟨x, hx, hPx⟩ := hEsupp P hP
    exact Finset.mem_biUnion.2 ⟨x, hx, hPx⟩
  · rw [Finsupp.notMem_support_iff.1 hP, zpow_zero]

theorem divisorProdPow_inv {X G : Type} [CommGroup G] (ω : X → G) (D : X →₀ ℤ) :
    divisorProdPow (fun Q => (ω Q)⁻¹) D = (divisorProdPow ω D)⁻¹ := by
  rw [divisorProdPow_eq, divisorProdPow_eq, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun Q _ => inv_zpow _ _

end FunctionFieldLFunctionRoots
end G
end PadicSections
