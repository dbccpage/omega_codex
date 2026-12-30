import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CubicCover.BranchFunction
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.Main
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.KummerStepGenus
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.GenusZero
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance

noncomputable section

namespace PadicSections
namespace G
namespace ExG1CurveB

open B ExG1CurveA Polynomial

variable (k : Type) [Field k]

def CubicCoverPolynomial : Polynomial (RatFunc k) := X ^ 3 - C (fx k)

theorem irreducible_Pc : Irreducible (CubicCoverPolynomial k) := X_pow_sub_C_irreducible_of_prime Nat.prime_three branchFunction_not_cube

instance CubicCoverPolynomialIrreducible : Fact (Irreducible (CubicCoverPolynomial k)) := ⟨irreducible_Pc k⟩

abbrev Lc : Type := AdjoinRoot (CubicCoverPolynomial k)

theorem root_cube : (AdjoinRoot.root (CubicCoverPolynomial k)) ^ 3 = algebraMap (RatFunc k) (Lc k) (fx k) := by
  have h : aeval (AdjoinRoot.root (CubicCoverPolynomial k)) (CubicCoverPolynomial k) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have h' : aeval (AdjoinRoot.root (CubicCoverPolynomial k)) (X ^ 3 - C (fx k)) = 0 := h
  rw [map_sub, map_pow, aeval_X, aeval_C] at h'
  exact sub_eq_zero.1 h'

theorem hyp [IsAlgClosed k] (h3 : (3 : k) ≠ 0) : twHyp k (RatFunc k) 0 3 :=
  ⟨inferInstance, RatFuncLinearPrimes.isFunField, RatFuncGenusZero.isGenus, by norm_num, by exact_mod_cast h3⟩

theorem notPow : Units.mk0 (fx k) branchFunction_ne_zero ∉ twPow (RatFunc k) 3 :=
  mk0_notMem_twPow_of_not_pow branchFunction_ne_zero (fun ⟨c, hc⟩ => branchFunction_not_cube c hc)

open Classical in
theorem hur [IsAlgClosed k] (h3 : (3 : k) ≠ 0) :
    IsFunField k (Lc k) ∧
      (∀ gE : ℤ, IsGenus k (Lc k) gE →
        2 * gE - 2 = (3 : ℤ) * (2 * (0 : ℕ) - 2) + ((3 : ℤ) - 1) *
          (((S3 k).filter fun V => ¬ ((3 : ℕ) : ℤ) ∣ BranchFunctionDivisor k V).card : ℤ)) ∧
      ({W : HPlace k (Lc k) | twOverS k (RatFunc k) (S3 k) (Lc k) W.1}.ncard : ℤ) =
        ((3 : ℕ) : ℤ) * (S3 k).card - (((3 : ℕ) : ℤ) - 1) *
          (((S3 k).filter fun V => ¬ ((3 : ℕ) : ℤ) ∣ BranchFunctionDivisor k V).card : ℤ) :=
  kummerCoverHurwitzFormula_holds k (RatFunc k) (S3 k) 0 3 (hyp k h3)
    Nat.prime_three _ branchFunction_mem_twU (notPow k) (BranchFunctionDivisor k) isDivOf_branchFunction (Lc k) (AdjoinRoot.root (CubicCoverPolynomial k)) (root_cube k)
    (IntermediateField.adjoin_root_eq_top (CubicCoverPolynomial k))

open Classical in
theorem filt_card : ((S3 k).filter fun V => ¬ ((3 : ℕ) : ℤ) ∣ BranchFunctionDivisor k V).card = 3 := by
  simp only [Nat.cast_ofNat]
  rw [S3_filter, S3_card]

variable {k} [IsAlgClosed k] (h3 : (3 : k) ≠ 0)
include h3

theorem isFun : IsFunField k (Lc k) := (hur k h3).1

theorem genus_eq {g : ℤ} (hg : IsGenus k (Lc k) g) : g = 1 := by
  have h := (hur k h3).2.1 g hg
  rw [filt_card] at h
  push_cast at h
  omega

theorem genus : IsGenus k (Lc k) ((1 : ℕ) : ℤ) := by
  obtain ⟨g, hg⟩ := PadicSections.K.exists_isGenus_of_isFunField k (Lc k) (isFun h3)
  have h1 : g = 1 := by exact_mod_cast genus_eq h3 hg
  subst h1
  exact hg

theorem ncard_over : {W : HPlace k (Lc k) | twOverS k (RatFunc k) (S3 k) (Lc k) W.1}.ncard = 3 := by
  have h := (hur k h3).2.2
  rw [filt_card, S3_card] at h
  push_cast at h
  omega

end ExG1CurveB
end G
end PadicSections
