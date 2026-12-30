import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.VanishingPolynomial

noncomputable section

namespace PadicSections
namespace G
namespace BasisTraceComputation

open Polynomial Module

variable (R : Type) [CommRing R] (Y : Finset R)

theorem isUnit_algebraMap_EP : IsUnit (algebraMap R[X] (StableImageTrace.A0 R Y) (VanishingPolynomial.VanishingPolynomialWithZero R Y)) := by
  unfold VanishingPolynomial.VanishingPolynomialWithZero
  exact IsLocalization.Away.algebraMap_isUnit _

def wi : StableImageTrace.A0 R Y := ↑(isUnit_algebraMap_EP R Y).unit⁻¹

theorem inv_mul_algebraMap_vanishingPolynomial : wi R Y * algebraMap R[X] (StableImageTrace.A0 R Y) (VanishingPolynomial.VanishingPolynomialWithZero R Y) = 1 :=
  IsUnit.val_inv_mul _

theorem wi_mul_algebraMap_X_mul_prod_eq_one : wi R Y * algebraMap R[X] (StableImageTrace.A0 R Y) (X * ∏ a ∈ Y, (X - C a)) = 1 :=
  inv_mul_algebraMap_vanishingPolynomial R Y

def ev (N : ℕ) (j : Fin (N * (Y.card + 2) + 1)) : StableImageTrace.A0 R Y := wi R Y ^ N * StableImageTrace.yA R Y ^ (j : ℕ)

theorem poleFiltration_eq_span_range (N : ℕ) : StableImageTrace.PoleOrderFiltrationStep R Y N = Submodule.span R (Set.range (ev R Y N)) := by
  unfold StableImageTrace.PoleOrderFiltrationStep
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  have h1 : wi R Y ^ N * algebraMap R[X] (StableImageTrace.A0 R Y) (X * ∏ a ∈ Y, (X - C a)) ^ N = 1 := by
    rw [← mul_pow, wi_mul_algebraMap_X_mul_prod_eq_one, one_pow]
  constructor
  · rintro ⟨j, hj, hz⟩
    refine ⟨⟨j, Nat.lt_succ_of_le hj⟩, ?_⟩
    simp only [ev]
    rw [← hz]
    linear_combination z * h1
  · rintro ⟨j, rfl⟩
    refine ⟨j, Nat.le_of_lt_succ j.isLt, ?_⟩
    simp only [ev]
    linear_combination StableImageTrace.yA R Y ^ (j : ℕ) * h1

theorem algebraMap_A0_injective : Function.Injective (algebraMap R[X] (StableImageTrace.A0 R Y)) := by
  refine (IsLocalization.injective_iff_isRegular
    (M := Submonoid.powers (X * ∏ a ∈ Y, (X - C a))) (S := StableImageTrace.A0 R Y)).2 ?_
  rintro ⟨_, n, rfl⟩
  exact ((VanishingPolynomial.vanishingPolynomial_EP_monic R Y).pow n).isRegular

theorem smul_eq (r : R) (x : StableImageTrace.A0 R Y) : r • x = algebraMap R[X] (StableImageTrace.A0 R Y) (C r) * x := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R R[X] (StableImageTrace.A0 R Y), Polynomial.algebraMap_eq]

theorem linearIndependent_poleFiltration_family (N : ℕ) : LinearIndependent R (ev R Y N) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hs : ∑ j, c j • ev R Y N j = wi R Y ^ N *
      algebraMap R[X] (StableImageTrace.A0 R Y) (∑ j : Fin (N * (Y.card + 2) + 1), C (c j) * X ^ (j : ℕ)) := by
    simp only [ev, smul_eq, map_sum, map_mul, map_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hs] at hc
  have h1 : wi R Y ^ N * algebraMap R[X] (StableImageTrace.A0 R Y) (X * ∏ a ∈ Y, (X - C a)) ^ N = 1 := by
    rw [← mul_pow, wi_mul_algebraMap_X_mul_prod_eq_one, one_pow]
  have hP : algebraMap R[X] (StableImageTrace.A0 R Y) (∑ j : Fin (N * (Y.card + 2) + 1), C (c j) * X ^ (j : ℕ)) = 0 := by
    linear_combination (algebraMap R[X] (StableImageTrace.A0 R Y) (X * ∏ a ∈ Y, (X - C a)) ^ N) * hc -
      (algebraMap R[X] (StableImageTrace.A0 R Y) (∑ j : Fin (N * (Y.card + 2) + 1), C (c j) * X ^ (j : ℕ))) * h1
  rw [← map_zero (algebraMap R[X] (StableImageTrace.A0 R Y))] at hP
  have hP2 := congrArg (fun P => Polynomial.coeff P (i : ℕ)) (algebraMap_A0_injective R Y hP)
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hP2
  rw [Finset.sum_eq_single i] at hP2
  · simpa using hP2
  · intro j _ hj
    rw [if_neg]
    intro h
    exact hj (Fin.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ i) h

def bas (N : ℕ) : Basis (Fin (N * (Y.card + 2) + 1)) R (StableImageTrace.PoleOrderFiltrationStep R Y N) :=
  (Basis.span (linearIndependent_poleFiltration_family R Y N)).map (LinearEquiv.ofEq _ _ (poleFiltration_eq_span_range R Y N).symm)

theorem bas_coe (N : ℕ) (j : Fin (N * (Y.card + 2) + 1)) :
    ((bas R Y N j : StableImageTrace.PoleOrderFiltrationStep R Y N) : StableImageTrace.A0 R Y) = ev R Y N j := by
  simp [bas, Basis.span_apply]

theorem trace_core (N : ℕ) (Tb : Module.End R (StableImageTrace.A0 R Y))
    (hst : ∀ x ∈ StableImageTrace.PoleOrderFiltrationStep R Y N, Tb x ∈ StableImageTrace.PoleOrderFiltrationStep R Y N)
    (c : Fin (N * (Y.card + 2) + 1) → Fin (N * (Y.card + 2) + 1) → R)
    (hT : ∀ j, Tb (ev R Y N j) = ∑ i, c j i • ev R Y N i) :
    LinearMap.trace R (StableImageTrace.PoleOrderFiltrationStep R Y N) (Tb.restrict hst) = ∑ j, c j j := by
  rw [LinearMap.trace_eq_matrix_trace R (bas R Y N), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have h : Tb.restrict hst (bas R Y N j) = (bas R Y N).equivFun.symm (c j) := by
    apply Subtype.ext
    rw [Basis.equivFun_symm_apply, LinearMap.coe_restrict_apply, bas_coe, hT]
    simp [bas_coe]
  rw [h, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

end BasisTraceComputation
end G
end PadicSections
