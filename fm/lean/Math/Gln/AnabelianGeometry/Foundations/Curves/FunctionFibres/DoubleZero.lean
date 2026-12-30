import Gln.AnabelianGeometry.Foundations.Curves.FunctionFibres.ManyReducedFibres
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Residues.LaurentExpansion

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem laurentExpansion_mul_coeff {V : HPlace k L} {t : L} {φ : L →ₐ[k] LaurentSeries k}
    (hE : IsLaurentExpansionAt V t φ) (w : L) (n : ℤ) : (φ (w * t)).coeff n = (φ w).coeff (n - 1) := by
  rw [map_mul, hE.2.1, LaurentSeriesX, HahnSeries.coeff_mul_single, mul_one]

theorem valuation_pos_of_isUnif {V : HPlace k L} {t : L} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 (Voc_unif_ne_zero V ht)

theorem valuation_le_one_of_eq_mul_unif_pow {V : HPlace k L} {t x w : L} (ht : IsUnif V t) (m : ℕ)
    (hx : V.1.valuation x ≤ V.1.valuation t ^ m) (hw : x = w * t ^ m) : V.1.valuation w ≤ 1 := by
  have h0 : 0 < V.1.valuation t ^ m := pow_pos (valuation_pos_of_isUnif ht) m
  rw [hw, map_mul, map_pow] at hx
  exact (mul_le_mul_iff_of_pos_right h0).1 (by rw [one_mul]; exact hx)

theorem isUnif_ne_zero {V : HPlace k L} {t : L} (ht : IsUnif V t) : t ≠ 0 := fun h0 =>
  Voc_unif_ne_zero V ht (by rw [h0, map_zero])

theorem valuation_const_le_one (V : HPlace k L) (c : k) : V.1.valuation (algebraMap k L c) ≤ 1 :=
  (V.1.valuation_le_one_iff _).2 (V.2.1 c)

theorem laurent_coeff_eq_zero_of_double_zero {V : HPlace k L} {t : L} {φ : L →ₐ[k] LaurentSeries k} (hE : IsLaurentExpansionAt V t φ)
    {h : L} {a : k} (hv : V.1.valuation (h - algebraMap k L a) ≤ V.1.valuation t ^ 2) (n : ℤ)
    (hn : n < 2) : (φ (h - algebraMap k L a)).coeff n = 0 := by
  have ht0 := isUnif_ne_zero hE.1
  set w := (h - algebraMap k L a) * (t ^ 2)⁻¹ with hw
  have hx : h - algebraMap k L a = w * t ^ 2 := by
    rw [hw, inv_mul_cancel_right₀ (pow_ne_zero 2 ht0)]
  have hw1 := valuation_le_one_of_eq_mul_unif_pow hE.1 2 hv hx
  have e : h - algebraMap k L a = (w * t) * t := by rw [hx]; ring
  rw [e, laurentExpansion_mul_coeff hE, laurentExpansion_mul_coeff hE]
  exact (hE.2.2 w).1 hw1 _ (by omega)

theorem valuation_le_one_of_double_zero {V : HPlace k L} {t : L} (ht : IsUnif V t) {h : L} {a : k}
    (hv : V.1.valuation (h - algebraMap k L a) ≤ V.1.valuation t ^ 2) : V.1.valuation h ≤ 1 := by
  have h1 : V.1.valuation t ^ 2 ≤ 1 := pow_le_one₀ zero_le ht.1.le
  have e : h = (h - algebraMap k L a) + algebraMap k L a := by ring
  rw [e]
  exact (V.1.valuation.map_add _ _).trans (max_le (hv.trans h1) (valuation_const_le_one V a))

theorem expansion_coeff_one_eq_zero_of_double_zero {V : HPlace k L} {t : L} {φ : L →ₐ[k] LaurentSeries k} (hE : IsLaurentExpansionAt V t φ)
    {h : L} {a : k} (hv : V.1.valuation (h - algebraMap k L a) ≤ V.1.valuation t ^ 2) :
    (φ h).coeff 1 = 0 := by
  have h1 := laurent_coeff_eq_zero_of_double_zero hE hv 1 (by norm_num)
  have h2 : ((algebraMap k (LaurentSeries k)) a).coeff 1 = 0 := by
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by norm_num)]
  rw [map_sub, HahnSeries.coeff_sub, AlgHom.commutes, h2, sub_zero] at h1
  exact h1

theorem valuation_derivative_le_of_double_zero {V : HPlace k L} {t : L} {φ : L →ₐ[k] LaurentSeries k} (hE : IsLaurentExpansionAt V t φ)
    {h u : L} {a : k} (hv : V.1.valuation (h - algebraMap k L a) ≤ V.1.valuation t ^ 2)
    (hc : ∀ n : ℤ, (φ u).coeff n = ((n + 1 : ℤ) : k) * (φ h).coeff (n + 1)) :
    V.1.valuation u ≤ V.1.valuation t := by
  have ht0 := isUnif_ne_zero hE.1
  set w := u * t⁻¹ with hw
  have hx : u = w * t := by rw [hw, inv_mul_cancel_right₀ ht0]
  have hint := (hE.2.2 h).1 (valuation_le_one_of_double_zero hE.1 hv)
  have hw1 : V.1.valuation w ≤ 1 := by
    refine (hE.2.2 w).2 fun n hn => ?_
    have e1 : (φ w).coeff n = (φ u).coeff (n + 1) := by
      rw [hx, laurentExpansion_mul_coeff hE]; congr 1; ring
    rw [e1, hc]
    rcases lt_trichotomy (n + 1 + 1) 0 with h2 | h2 | h2
    · rw [hint _ h2, mul_zero]
    · have : ((n + 1 + 1 : ℤ) : k) = 0 := by rw [h2]; simp
      rw [this, zero_mul]
    · have h3 : n + 1 + 1 = 1 := by omega
      rw [h3, expansion_coeff_one_eq_zero_of_double_zero hE hv, mul_zero]
  rw [hx, map_mul]
  exact mul_le_of_le_one_left' hw1

theorem differential_divisor_pos_of_double_zero [IsAlgClosed k] (hF : IsFunField k L) {h : L} {K : HDiv k L}
    (hK : ∀ E : HDiv k L, O.FormIn E (O.dd (k := k) h) ↔ -K ≤ E) {V : HPlace k L} {t0 : L}
    (ht0 : IsUnif V t0) {a : k}
    (hv : V.1.valuation (h - algebraMap k L a) ≤ V.1.valuation t0 ^ 2) : 1 ≤ K V := by
  classical
  set E : HDiv k L := -K + Finsupp.single V (K V - 1) with hE
  have hEV : E V = -1 := by simp [hE]; omega
  have hEW : ∀ W, W ≠ V → E W = -K W := by
    intro W hW
    simp [hE, Ne.symm hW]
  have hin : O.FormIn E (O.dd (k := k) h) := by
    intro W t ht
    by_cases hW : W = V
    · subst hW
      obtain ⟨φ, hφ⟩ := laurentExpansion_at_places k L hF W t ht
      obtain ⟨u, hu, hc⟩ := laurentExpansion_auxiliary_holds k L hF W t φ hφ h
      refine ⟨u, hu, ?_⟩
      rw [hEV, neg_neg, zpow_one]
      have e : W.1.valuation t0 = W.1.valuation t := le_antisymm (ht.2 t0 ht0.1) (ht0.2 t ht.1)
      rw [e] at hv
      exact valuation_derivative_le_of_double_zero hφ hv hc
    · obtain ⟨f, hf, hfv⟩ := (hK (-K)).2 le_rfl W t ht
      exact ⟨f, hf, by rw [hEW W hW]; exact hfv⟩
  have h1 := (hK E).1 hin V
  rw [hEV, Finsupp.neg_apply] at h1
  omega

end G
end PadicSections
