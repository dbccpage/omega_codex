import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.CyclicCoverNewForms

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private lemma dlog_mul₃ {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    dlog (k := k) (a * b) = dlog (k := k) a + dlog (k := k) b := by
  unfold dlog dd
  rw [Derivation.leibniz, mul_inv, smul_add, smul_smul, smul_smul]
  rw [show a⁻¹ * b⁻¹ * a = b⁻¹ by field_simp, show a⁻¹ * b⁻¹ * b = a⁻¹ by field_simp, add_comm]

private lemma dlog_one₂ : dlog (k := k) (1 : F) = 0 := by
  unfold dlog dd
  rw [Derivation.map_one_eq_zero, smul_zero]

private lemma dlog_pow₃ {t : F} (ht : t ≠ 0) (m : ℕ) :
    dlog (k := k) (t ^ m) = (m : F) • dlog (k := k) t := by
  induction m with
  | zero => rw [pow_zero, dlog_one₂, Nat.cast_zero, zero_smul]
  | succ m ih =>
    rw [pow_succ, dlog_mul₃ (pow_ne_zero _ ht) ht, ih, Nat.cast_succ, add_smul, one_smul]

private lemma dlog_inv₄ {a : F} (ha : a ≠ 0) : dlog (k := k) a⁻¹ = -dlog (k := k) a := by
  have h := dlog_mul₃ (k := k) ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, dlog_one₂] at h
  rw [eq_neg_iff_add_eq_zero, add_comm, ← h]

private lemma dlog_zpow₄ {t : F} (ht : t ≠ 0) (n : ℤ) :
    dlog (k := k) (t ^ n) = (n : F) • dlog (k := k) t := by
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast, dlog_pow₃ ht, Int.cast_natCast]
  | negSucc m =>
    rw [zpow_negSucc, dlog_inv₄ (pow_ne_zero _ ht), dlog_pow₃ ht, Int.cast_negSucc,
      neg_smul]

end

theorem divisorOfRegularDlogImplication_holds (q : ℕ) : DivisorOfRegularDlogImplication.{u} q := by
  intro _ hDE hDI hDt hVC hFS k F _ _ _ _ _ hq hF f hf hlog
  obtain ⟨D0, hD0⟩ := hDE k F hq hF f hf
  have hdiv : ∀ (V : HPlace k F) (t : F), IsUnif V t → (q : ℤ) ∣ D0 V := by
    intro V t ht
    have htv : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
    have htp : 0 < V.1.valuation t := zero_lt_iff.2 htv
    have ht0 : t ≠ 0 := fun h0 => htv (by rw [h0, map_zero])
    set n := D0 V with hn
    have hfv : V.1.valuation f = V.1.valuation t ^ n := hD0 V t ht
    set w := f * (t ^ n)⁻¹ with hw
    have hw0 : w ≠ 0 := mul_ne_zero hf (inv_ne_zero (zpow_ne_zero _ ht0))
    have hwv : V.1.valuation w = 1 := by
      rw [hw, map_mul, map_inv₀, map_zpow₀, hfv, mul_inv_cancel₀ (zpow_ne_zero _ htv)]
    have hfw : f = t ^ n * w := by
      rw [hw]
      field_simp
    have hsplit : dlog (k := k) f = ((n : F) * t⁻¹) • dd (k := k) t + dlog (k := k) w := by
      rw [hfw, dlog_mul₃ (zpow_ne_zero _ ht0) hw0, dlog_zpow₄ ht0, dlog, smul_smul]
    obtain ⟨h, hh, hhv⟩ := (hFS k F hq hF 0 (dlog (k := k) f)).1 hlog V t ht
    rw [Finsupp.zero_apply, neg_zero, zpow_zero] at hhv
    obtain ⟨h', hh', hh'v⟩ := hDI k F hq hF V t ht w (le_of_eq hwv)
    have hwl : dlog (k := k) w = (w⁻¹ * h') • dd (k := k) t := by
      rw [dlog, hh', smul_smul]
    have heq : ((n : F) * t⁻¹) • dd (k := k) t = (h - w⁻¹ * h') • dd (k := k) t := by
      rw [sub_smul, ← hh, hsplit, hwl, add_sub_cancel_right]
    have hc : (n : F) * t⁻¹ = h - w⁻¹ * h' := smul_left_injective F (hDt k F hq hF V t ht) heq
    have hle : V.1.valuation ((n : F) * t⁻¹) ≤ 1 := by
      rw [hc]
      refine Valuation.map_sub_le _ hhv ?_
      rw [map_mul, map_inv₀, hwv, inv_one, one_mul]
      exact hh'v
    rw [map_mul, map_inv₀, mul_inv_le_iff₀ htp, one_mul] at hle
    by_contra hnd
    have hnk : (n : k) ≠ 0 := fun h0 => hnd ((CharP.intCast_eq_zero_iff k q n).1 h0)
    have h1 := hVC k F hq hF V (n : k) hnk
    rw [map_intCast] at h1
    rw [h1] at hle
    exact absurd ht.1 (not_lt.2 hle)
  refine ⟨Finsupp.mapRange (fun z : ℤ => z / (q : ℤ)) (by simp) D0, fun V t ht => ?_⟩
  rw [hD0 V t ht]
  congr 1
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul, Int.mul_ediv_cancel' (hdiv V t ht)]

theorem regularDlogOfCartierFixedImplication_holds (q : ℕ) : RegularDlogOfCartierFixedImplication.{u} q := by
  intro hG hD k F _ _ _ _ _ hq hF C hC ω hω hCω
  obtain ⟨f, hf, rfl⟩ := hG k F hq hF C hC ω hCω
  obtain ⟨D, hDf⟩ := hD k F hq hF f hf hω
  exact ⟨f, D, hf, hDf, rfl⟩

end Z
end PadicSections
