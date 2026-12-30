import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.RootStatements
import Gln.AnabelianGeometry.Foundations.LFunctions.RankTwoCoefficients.Part01
import Gln.AnabelianGeometry.Foundations.LFunctions.RankTwoCoefficients.CoefficientReflection
import Gln.AnabelianGeometry.Foundations.LFunctions.RankTwoCoefficients.CoefficientScaling

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem npoFinOfS_cf (hEC : EulerProductCoefficientIdentity) {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hF : B.IsFunField ka K) (hFP : DivisorPlaceFiniteness ka K) {l : ℕ} [Fact l.Prime]
    (pi : B.HPlace ka K → Kˣ) (f : Finset (B.HPlace ka K)) (y : HE.GK K → PadicAlgCl l)
    (ch : Ide ka K →* (PadicAlgCl l)ˣ) (b : B.HPlace ka K → PadicAlgCl l) (hb0 : ∀ x, b x ≠ 0)
    (hb : ∀ x (n : ℕ), y (frX x ^ n) = b x ^ n + (b x)⁻¹ ^ n) (A : Multiset (PadicAlgCl l))
    (hA : ∀ m : ℕ, 1 ≤ m → tS pi f y ch m = -ps A m) (z : ℤ) :
    cf pi (completeHomogDivisorProd fun x => y (frX x)) ch f z = prodOneSubCoeffInt A z := by
  by_cases hz : z < 0
  · rw [prodOneSubCoeffInt, if_pos hz]
    unfold cf
    apply finsum_eq_zero_of_forall_eq_zero
    intro E
    rw [finsum_eq_if, if_neg]
    rintro ⟨h0, hd, _⟩
    have := deg_eq_sum_support_of_nonneg E h0
    omega
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ z)
    have hla : ∀ E : B.HDiv ka K, 0 ≤ E → (∀ v ∈ f, E v = 0) →
        completeHomogDivisorProd (fun x => y (frX x)) E =
          ∏ x ∈ E.support, hC (({b x, (b x)⁻¹} : Multiset (PadicAlgCl l))) (E x).toNat := by
      intro E _ _
      unfold completeHomogDivisorProd
      apply Finset.prod_congr rfl
      intro x _
      rw [completeHomogeneous_pair_eq_recursion, mul_inv_cancel₀ (hb0 x)]
      congr 1
      have := hb x 1
      simpa using this
    have hy : ∀ x, x ∉ f → ∀ k : ℕ, 1 ≤ k →
        y (frX x ^ k) = ps (({b x, (b x)⁻¹} : Multiset (PadicAlgCl l))) k := by
      intro x _ k _
      rw [hb x k]
      simp [ps]
    have key := (hEC ka K hF hFP l pi f _ y ch (fun x => ({b x, (b x)⁻¹} : Multiset (PadicAlgCl l)))
      hla hy A 0).mp (by intro m hm; rw [hA m hm]; simp [ps])
    rw [Multiset.map_zero, Multiset.prod_zero, mul_one] at key
    have := congrArg (PowerSeries.coeff n) key
    rw [PowerSeries.coeff_mk] at this
    rw [this, prodOneSubCoeffInt, if_neg hz]
    simp

end FunctionFieldLFunctionRoots
end G
end PadicSections
