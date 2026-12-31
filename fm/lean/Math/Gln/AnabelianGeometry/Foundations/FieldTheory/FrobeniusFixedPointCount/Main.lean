import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.OneElementStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.WeightSum
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.InnerSum

noncomputable section

namespace PadicSections
namespace G

theorem frobeniusPowFixedRoots_of_per (hP : QuadraticFixedCountPerElement) : QuadraticFixedPointFormula := by
  intro p _ hp hp2 F _ _ _ hF ψ χ hψ hχ t₀ m hm
  classical
  have hF2 : 2 < Fintype.card F := by
    have h2 := hp.two_le
    have h3 : 3 ≤ p := by omega
    rw [hF]; nlinarith
  have hQ := QuadraticFixedPointSum.wt_mul_fst p (ψ := ψ) hχ hF2
    (fun _ => ((Fintype.card F ^ m : ℕ) : AlgebraicClosure ℚ))
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hQ, zero_sub]
  have hB : ∀ h : ShiftScaleGroup p F, (QuadraticFixedPointCount p t₀ m h : AlgebraicClosure ℚ) =
      (((if Multiplicative.toAdd h.1 = 0 then p else 0 : ℕ)) : AlgebraicClosure ℚ) +
      (((Fintype.card F - 1) * p : ℕ) : AlgebraicClosure ℚ) *
        (∑ x ∈ FrobeniusPowFixedRoots F m,
          (if x ≠ 0 ∧ FrobeniusOrbitNorm F m x = algebraMap F _ ((h.2⁻¹ : Fˣ) : F) ∧
              FrobeniusOrbitTrace F m (x ^ 2 + algebraMap F _ t₀ * x) +
                  FrobeniusOrbitTrace F m (x ^ 2 + algebraMap F _ t₀ * x) ^ p =
                -(((Multiplicative.toAdd h.1).val : ℕ) : AlgebraicClosure F)
            then (1 : AlgebraicClosure ℚ) else 0)) := by
    intro h
    rw [hP p hp hp2 F hF t₀ m hm h, Nat.cast_add, Nat.cast_mul, Finset.card_filter, Nat.cast_sum]
    congr 2
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs <;> simp
  simp_rw [hB, mul_add, Finset.sum_add_distrib]
  have h1 := QuadraticFixedPointSum.wt_mul_fst p (ψ := ψ) hχ hF2
    (fun a => (((if Multiplicative.toAdd a = 0 then p else 0 : ℕ)) : AlgebraicClosure ℚ))
  rw [h1, zero_add]
  simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  have h2 : ∀ x ∈ FrobeniusPowFixedRoots F m, (∑ h : ShiftScaleGroup p F,
      (if x ≠ 0 ∧ FrobeniusOrbitNorm F m x = algebraMap F _ ((h.2⁻¹ : Fˣ) : F) ∧
          FrobeniusOrbitTrace F m (x ^ 2 + algebraMap F _ t₀ * x) +
              FrobeniusOrbitTrace F m (x ^ 2 + algebraMap F _ t₀ * x) ^ p =
            -(((Multiplicative.toAdd h.1).val : ℕ) : AlgebraicClosure F)
        then QuadraticFamilyWeight p ψ χ h * (((Fintype.card F - 1) * p : ℕ) : AlgebraicClosure ℚ) else 0)) =
      (((Fintype.card F - 1) * p : ℕ) : AlgebraicClosure ℚ) *
      (ψ (PreimageInBaseField (FrobeniusOrbitTrace F m (x ^ 2 + algebraMap F _ t₀ * x))) *
        χ (PreimageInBaseField (FrobeniusOrbitNorm F m x))) := by
    intro x hx
    rw [← QuadraticFixedInnerSum.inner hp hp2 hF hψ hχ t₀ m hm x ((QuadraticFixedPointSum.mem_fix m hm x).mp hx),
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  unfold TwistedQuadraticSumExtension
  rw [Nat.cast_mul, Nat.cast_mul]
  ring

end G
end PadicSections
