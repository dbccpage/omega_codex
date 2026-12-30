import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LogarithmicForms.TorsionAsForms

noncomputable section

namespace PadicSections
namespace K
namespace DlogDivisorProducts

open PadicSections.B

variable {k Fb : Type} [Field k] [Field Fb] [Algebra k Fb]

theorem dlog_one : PadicSections.O.dlog (k := k) (1 : Fb) = 0 := by
  simp [PadicSections.O.dlog]

theorem dlog_mul {a b : Fb} (ha : a ≠ 0) (hb : b ≠ 0) :
    PadicSections.O.dlog (k := k) (a * b) = PadicSections.O.dlog (k := k) a + PadicSections.O.dlog (k := k) b := by
  simp only [PadicSections.O.dlog, PadicSections.O.dd, Derivation.leibniz, smul_add, smul_smul]
  rw [add_comm]
  congr 2
  all_goals field_simp

theorem dlog_inv {a : Fb} (ha : a ≠ 0) : PadicSections.O.dlog (k := k) a⁻¹ = -PadicSections.O.dlog (k := k) a := by
  have h := dlog_mul (k := k) ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, dlog_one] at h
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact h.symm

theorem dlog_npow {a : Fb} (ha : a ≠ 0) (n : ℕ) :
    PadicSections.O.dlog (k := k) (a ^ n) = n • PadicSections.O.dlog (k := k) a := by
  induction n with
  | zero => rw [pow_zero, dlog_one, zero_smul]
  | succ n ih => rw [pow_succ, dlog_mul (pow_ne_zero _ ha) ha, ih, succ_nsmul]

theorem dlog_zpow {a : Fb} (ha : a ≠ 0) (n : ℤ) :
    PadicSections.O.dlog (k := k) (a ^ n) = n • PadicSections.O.dlog (k := k) a := by
  rcases n with m | m
  · rw [Int.ofNat_eq_natCast, zpow_natCast, dlog_npow ha, natCast_zsmul]
  · rw [zpow_negSucc, dlog_inv (pow_ne_zero _ ha), dlog_npow ha, negSucc_zsmul]

theorem dlog_prod {ι : Type} (s : Finset ι) (f : ι → Fb) (n : ι → ℤ) (hf : ∀ i, f i ≠ 0) :
    PadicSections.O.dlog (k := k) (∏ i ∈ s, f i ^ n i) = ∑ i ∈ s, n i • PadicSections.O.dlog (k := k) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dlog_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      dlog_mul (zpow_ne_zero _ (hf a)) (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hf i)),
      dlog_zpow (hf a), ih]

theorem isDiv_one : IsDivOf k Fb 1 0 := fun V t _ => by simp

theorem isDiv_mul {f g : Fb} {D D' : HDiv k Fb} (hf : IsDivOf k Fb f D)
    (hg : IsDivOf k Fb g D') : IsDivOf k Fb (f * g) (D + D') := fun V t ht => by
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDiv_inv {f : Fb} {D : HDiv k Fb} (hf : IsDivOf k Fb f D) :
    IsDivOf k Fb f⁻¹ (-D) := fun V t ht => by
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

theorem isDiv_zpow {f : Fb} {D : HDiv k Fb} (hf : IsDivOf k Fb f D) (n : ℤ) :
    IsDivOf k Fb (f ^ n) (n • D) := fun V t ht => by
  rw [map_zpow₀, hf V t ht, Finsupp.smul_apply, smul_eq_mul, ← zpow_mul']

theorem isDiv_prod {ι : Type} (s : Finset ι) (f : ι → Fb) (n : ι → ℤ) (D : ι → HDiv k Fb)
    (h : ∀ i, IsDivOf k Fb (f i) (D i)) :
    IsDivOf k Fb (∏ i ∈ s, f i ^ n i) (∑ i ∈ s, n i • D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDiv_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact isDiv_mul (isDiv_zpow (h a) _) ih

end DlogDivisorProducts
end K
end PadicSections
