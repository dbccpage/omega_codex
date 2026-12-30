import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TateModule.RootsOfUnity

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotC3

open PadicSections.B PadicSections.V Matrix

variable {K F1 F2 : Type} [Field K] [Field F1] [Field F2] [Algebra K F1] [Algebra K F2]
  {p : ℕ} [Fact p.Prime] {ι1 ι2 : Type} [Fintype ι1] [DecidableEq ι1]

def mat (φ1 : TateMod K F1 p ≃+ (ι1 → ℤ_[p])) (φ2 : TateMod K F2 p ≃+ (ι2 → ℤ_[p]))
    (A : TateMod K F1 p →+ TateMod K F2 p) : Matrix ι2 ι1 ℤ_[p] :=
  fun i j => φ2 (A (φ1.symm (Pi.single j 1))) i

theorem lin (φ1 : TateMod K F1 p ≃+ (ι1 → ℤ_[p])) (hφ1 : IsTateBasis p φ1)
    (φ2 : TateMod K F2 p ≃+ (ι2 → ℤ_[p])) (hφ2 : IsTateBasis p φ2)
    (A : TateMod K F1 p →+ TateMod K F2 p) (hA : ∀ x n, x.1 n = 0 → (A x).1 n = 0) (a : ℤ_[p])
    (v : ι1 → ℤ_[p]) : φ2 (A (φ1.symm (a • v))) = a • φ2 (A (φ1.symm v)) := by
  funext i
  apply padicInt_eq_of_forall_toZModPow_eq
  intro n
  have lev : ∀ w : ι1 → ℤ_[p], (∀ j, PadicInt.toZModPow n (w j) = 0) →
      ∀ j, PadicInt.toZModPow n (φ2 (A (φ1.symm w)) j) = 0 := by
    intro w hw j
    have h1 : (φ1.symm w).1 n = 0 :=
      (hφ1 _ n).2 (fun j => by rw [AddEquiv.apply_symm_apply]; exact (exists_eq_pow_mul_iff_toZModPow_eq_zero _ _).2 (hw j))
    exact (exists_eq_pow_mul_iff_toZModPow_eq_zero _ _).1 ((hφ2 _ n).1 (hA _ n h1) j)
  set c : ℕ := (PadicInt.toZModPow n a).val with hcdef
  have hc : PadicInt.toZModPow n (c : ℤ_[p]) = PadicInt.toZModPow n a := by
    rw [map_natCast, hcdef, ZMod.natCast_zmod_val]
  have split : a • v = (a - (c : ℤ_[p])) • v + c • v := by
    rw [sub_smul, Nat.cast_smul_eq_nsmul, sub_add_cancel]
  have hw : ∀ j, PadicInt.toZModPow n (((a - (c : ℤ_[p])) • v) j) = 0 := by
    intro j
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, hc, sub_self, zero_mul]
  rw [split, map_add φ1.symm, map_add A, map_add φ2, map_nsmul φ1.symm, map_nsmul A, map_nsmul φ2,
    Pi.add_apply, map_add, lev _ hw i, zero_add, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    nsmul_eq_mul, map_mul, map_mul, hc]

theorem mat_spec (φ1 : TateMod K F1 p ≃+ (ι1 → ℤ_[p])) (hφ1 : IsTateBasis p φ1)
    (φ2 : TateMod K F2 p ≃+ (ι2 → ℤ_[p])) (hφ2 : IsTateBasis p φ2)
    (A : TateMod K F1 p →+ TateMod K F2 p) (hA : ∀ x n, x.1 n = 0 → (A x).1 n = 0)
    (x : TateMod K F1 p) : φ2 (A x) = mat φ1 φ2 A *ᵥ φ1 x := by
  have hx : φ1 x = ∑ j, (φ1 x j) • (Pi.single j 1 : ι1 → ℤ_[p]) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← φ1.symm_apply_apply x, hx]
  rw [map_sum φ1.symm, map_sum A, map_sum φ2]
  funext i
  simp only [Finset.sum_apply, lin φ1 hφ1 φ2 hφ2 A hA, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, mat]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end YFixQuotC3
end H
end PadicSections
