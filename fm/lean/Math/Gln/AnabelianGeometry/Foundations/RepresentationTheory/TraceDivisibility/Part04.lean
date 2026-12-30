import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.DegreeCharacters
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.SlopeDecomposition.FrobeniusPoints
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters
open SymmetricFunctionAlgebra.ExponentialSumDivisibility TorsionDistinctUnits
theorem k4_holds : K4 := by
  intro K _ _ Z φ De N c B A h1 hD hu hA hB H
  set F := ms A - ∑ i, (c i : K) • ms (B i) with hF
  have hl : ∀ θ : K → K, θ 0 = 0 → Finsupp.linearCombination K (fun x : Kˣ => θ x) F = (A.map θ).sum - ∑ i, (c i : K) * ((B i).map θ).sum := fun θ h => by
    simp only [hF, map_sub, map_sum, map_smul, linearCombination_ms_eq_sum_map _ θ h, smul_eq_mul]
  have h2 := conv De.support id De F 0 fun j hj => by
    unfold ew
    rw [map_zero, hl (· ^ j) (zero_pow (by omega))]
    exact (H j hj).symm
  have h3 : F = 0 := by
    ext x
    exact core De.support id De F ⊥ (Finsupp.support_nonempty_iff.2 hD) hu (fun k hk z => by simp [Finsupp.mem_support_iff.1 hk]) (fun w => by rw [← h2]; simp) x
  ext w
  have h4 : ∀ B : Multiset K, (B.map fun b => if w = b then (1 : K) else 0).sum = B.count w := fun B => by
    induction B using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, Multiset.count_cons, add_comm]
  simp only [Multiset.count_add, Multiset.count_sum', Multiset.count_nsmul]
  by_cases hw : w = 0
  · simp [hw, Multiset.count_eq_zero.2 hA, Multiset.count_eq_zero.2 (hB _)]
  have h5 := hl (fun b => if w = b then (1 : K) else 0) (by simp [hw])
  simp only [h3, map_zero, h4] at h5
  have h6 : A.count w • (1 : Z) = ∑ i, (B i).count w • c i := Subtype.ext (by
    simpa [mul_comm] using sub_eq_zero.1 h5.symm)
  have h7 := congrArg φ h6
  simp only [map_nsmul, map_sum, h1] at h7
  simp only [nsmul_eq_mul, mul_one] at h7
  zify
  rw [h7, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := Int.toNat_sub_toNat_neg (φ (c i))
  linear_combination (-(Multiset.count w (B i) : ℤ)) * this
end PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters
