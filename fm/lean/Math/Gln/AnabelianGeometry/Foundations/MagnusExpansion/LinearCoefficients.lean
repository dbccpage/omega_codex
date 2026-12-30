import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FreeGroupSymbols
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.WordEvaluation

namespace PadicSections
namespace MagnusFiltration

open TrivSqZeroExt
open Classical

theorem snd_freeAlgebra_lift_inr {S : Type} [CommRing S] (s : Bool → S) (P : FreeAlgebra ℤ Bool) :
    (FreeAlgebra.lift ℤ (fun j => (inr (s j) : TrivSqZeroExt S S)) P).snd =
      (coef P (FreeMonoid.of true) : S) * s true +
      (coef P (FreeMonoid.of false) : S) * s false := by
  rw [freeAlgebra_lift_eq_sum_coeff, Finsupp.sum, snd_sum]
  simp_rw [snd_smul, snd_freeMonoid_lift_inr, smul_add, smul_ite, smul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq']
  simp only [Finsupp.mem_support_iff, coef, zsmul_eq_mul]
  split_ifs with h1 h2 h2 <;> simp_all

theorem ChiB_cls_eval (p : ℕ) (N : ℕ) (hN : 1 ≤ N) (P : FreeAlgebra ℤ Bool) (s : Bool → ZMod p) :
    (FreeAlgebra.lift (ZMod p) (fun j => (inr (s j) : TrivSqZeroExt (ZMod p) (ZMod p)))
      (cls p (fun _ => 1) N P)).snd =
      ((coef P (FreeMonoid.of true) / (p : ℤ) ^ (N - 1) : ℤ) : ZMod p) * s true +
      ((coef P (FreeMonoid.of false) / (p : ℤ) ^ (N - 1) : ℤ) : ZMod p) * s false := by
  unfold cls
  rw [Finsupp.sum, map_sum, snd_sum]
  refine (Finset.sum_congr rfl (g := fun w =>
      (if w = FreeMonoid.of true then ((coef P w / (p : ℤ) ^ (N - 1) : ℤ) : ZMod p) * s true
        else 0) +
      (if w = FreeMonoid.of false then ((coef P w / (p : ℤ) ^ (N - 1) : ℤ) : ZMod p) * s false
        else 0)) fun w _ => ?_).trans ?_
  · by_cases hw : freeMonoidWordWeight (fun _ => 1) w ≤ N
    · rw [if_pos hw, map_smul, snd_smul, freeAlgebra_lift_word, snd_freeMonoid_lift_inr, smul_eq_mul, mul_add]
      congr 1 <;> split_ifs with h <;> simp [h, freeMonoidWordWeight_of, coef]
    · rw [if_neg hw, map_zero, snd_zero]
      have h1 : w ≠ FreeMonoid.of true := by
        rintro rfl; rw [freeMonoidWordWeight_of] at hw; omega
      have h2 : w ≠ FreeMonoid.of false := by
        rintro rfl; rw [freeMonoidWordWeight_of] at hw; omega
      simp [h1, h2]
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finsupp.mem_support_iff]
    split_ifs with h1 h2 h2 <;> simp_all [coef]

end MagnusFiltration
end PadicSections
