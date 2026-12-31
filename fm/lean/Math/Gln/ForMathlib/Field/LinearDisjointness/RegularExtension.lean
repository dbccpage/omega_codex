import Gln.ForMathlib.Compatibility02.Lemmas

open Polynomial
open scoped TensorProduct

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

namespace FunctionField

instance instIsIntegrallyClosedInSubtypeMemIntermediateFieldAlgebraicClosure : IsIntegrallyClosedIn (algebraicClosure k K) K :=
  inferInstanceAs (IsIntegrallyClosedIn (integralClosure k K) K)

end FunctionField

instance IsAlgClosed.isIntegrallyClosedIn {A : Type*} [CommRing A] [IsDomain A]
    [Algebra k A] [IsAlgClosed k] :
    IsIntegrallyClosedIn k A :=
  isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k A).injective, fun {x} hx ↦
    minpoly.mem_range_of_degree_eq_one k x
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx))⟩

theorem Algebra.TensorProduct.isIntegrallyClosedIn_of_isDomain (k' : Type*) {A : Type*}
    [Field k'] [Algebra k k']
    [IsAlgClosed k'] [CommRing A] [Nontrivial A] [Algebra k A] [IsDomain (k' ⊗[k] A)] :
      IsIntegrallyClosedIn k A := by
  refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap k A).injective, fun {a} ha ↦ ?_⟩
  have integral : IsIntegral k' (1 ⊗ₜ a : k' ⊗[k] A) :=
    (ha.map (includeRight (R := k) (A := k'))).tower_top
  obtain ⟨c, eq : c ⊗ₜ 1 = 1 ⊗ₜ a⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral integral
  obtain ⟨l, one⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero' k')
  exact ⟨l c, by simpa [one, Algebra.smul_def] using congr(_root_.TensorProduct.lid k A (l.rTensor A $eq))⟩

theorem transcendental_iff_linearIndependent_pow {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {t : A} : Transcendental R t ↔ LinearIndependent R fun n : ℕ ↦ t ^ n := by
  have powers := Polynomial.linearIndependent_powers_iff_aeval (Algebra.lmul R A t) 1
  simp only [← map_pow, Polynomial.aeval_algHom_apply] at powers
  simpa [transcendental_iff] using powers.symm
