import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CurveZetaFunction.DivisorClasses

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def divisorClassesOfDegree (hbase : FunctionFieldBasicProperties ka K) (hfp : DivisorPlaceFiniteness ka K) (k : ℤ) : Finset (DivisorClassGroup ka K) :=
  (finite_divisorClass_degree_eq hbase hfp k).toFinset

theorem mem_divisorClassesOfDegree (hbase : FunctionFieldBasicProperties ka K) (hfp : DivisorPlaceFiniteness ka K) (k : ℤ) (c : DivisorClassGroup ka K) :
    c ∈ divisorClassesOfDegree hbase hfp k ↔ divisorClassDegree hbase c = k := by
  rw [divisorClassesOfDegree, Set.Finite.mem_toFinset]; rfl

def divisorClassPowerSum (hbase : FunctionFieldBasicProperties ka K) (hfp : DivisorPlaceFiniteness ka K) (k : ℤ) : ℤ :=
  ∑ c ∈ divisorClassesOfDegree hbase hfp k, (Nat.card ka : ℤ) ^ divisorClassDim c

theorem card_sub_one_mul_effectiveCount_eq [Finite ka] (hbase : FunctionFieldBasicProperties ka K) (hfp : DivisorPlaceFiniteness ka K) (k : ℤ) :
    ((Nat.card ka : ℤ) - 1) * effectiveDivisorCount ka K k = divisorClassPowerSum hbase hfp k - (divisorClassesOfDegree hbase hfp k).card := by
  have hq : 1 ≤ Nat.card ka := Nat.one_le_iff_ne_zero.2 (Nat.card_pos (α := ka)).ne'
  rw [effectiveDivisorCount_eq_sum_divisorClass hbase hfp k, divisorClassPowerSum]
  push_cast
  rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h := ncard_effective_in_class_mul_add_one hbase c
  have h2 : ((({E : B.HDiv ka K | 0 ≤ E ∧ (E : DivisorClassGroup ka K) = c}.ncard * (Nat.card ka - 1) + 1 : ℕ)) : ℤ) =
      ((Nat.card ka ^ divisorClassDim c : ℕ) : ℤ) := by rw [h]
  push_cast [Nat.cast_sub hq] at h2
  rw [← h2]
  simp
  ring

theorem divisorClassPowerSum_of_neg (hbase : FunctionFieldBasicProperties ka K) (hfp : DivisorPlaceFiniteness ka K) {k : ℤ} (hk : k < 0) :
    divisorClassPowerSum hbase hfp k = (divisorClassesOfDegree hbase hfp k).card := by
  rw [divisorClassPowerSum, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [mem_divisorClassesOfDegree] at hc
  have hd : (Quotient.out c : B.HDiv ka K).deg < 0 := by
    rw [← divisorClassDegree_mk hbase, divisorClass_mk_out, hc]; exact hk
  have h0 : divisorClassDim c = 0 := by
    unfold divisorClassDim
    rw [hbase.2.2.1 _ hd, finrank_bot]
  rw [h0, pow_zero, Nat.cast_one]

theorem card_divisorClassesOfDegree_eq_card_zero (hbase : FunctionFieldBasicProperties ka K) (hfp : DivisorPlaceFiniteness ka K) {D1 : B.HDiv ka K} (hD1 : D1.deg = 1)
    (k : ℤ) : (divisorClassesOfDegree hbase hfp k).card = (divisorClassesOfDegree hbase hfp 0).card := by
  refine Finset.card_bij' (fun c _ => c - k • (D1 : DivisorClassGroup ka K)) (fun c _ => c + k • (D1 : DivisorClassGroup ka K))
    ?_ ?_ ?_ ?_
  · intro c hc
    rw [mem_divisorClassesOfDegree] at hc ⊢
    rw [map_sub, map_zsmul, hc, divisorClassDegree_mk, hD1, smul_eq_mul, mul_one, sub_self]
  · intro c hc
    rw [mem_divisorClassesOfDegree] at hc ⊢
    rw [map_add, map_zsmul, hc, divisorClassDegree_mk, hD1, smul_eq_mul, mul_one, zero_add]
  · intro c _; simp
  · intro c _; simp

end FunctionFieldLFunctionRoots
end G
end PadicSections
