import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.Statements

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem zpow_anti {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (x : Γ) (hx0 : x ≠ 0)
    (hx : x ≤ 1) (a b : ℤ) (h : a ≤ b) : x ^ b ≤ x ^ a := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b = a + m := ⟨(b - a).toNat, by omega⟩
  rw [hm, zpow_add₀ hx0, zpow_natCast]
  exact mul_le_of_le_one_right' (pow_le_one' hx m)

theorem formIn_neg_mono {k F : Type} [Field k] [Field F] [Algebra k F] {G G' : HDiv k F}
    (hG : G' ≤ G) {ω : KaehlerDifferential k F} (h : FormIn (-G) ω) : FormIn (-G') ω := by
  intro V t ht
  obtain ⟨h', he, hv⟩ := h V t ht
  refine ⟨h', he, le_trans hv ?_⟩
  simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg]
  exact zpow_anti _ (Voc_unif_ne_zero V ht) ht.1.le _ _ (hG V)

theorem exNe_mono {k F : Type} [Field k] [Field F] [Algebra k F] {G G' : HDiv k F}
    (hG : G' ≤ G) (h : HasExactFormDivisorGe (k := k) G) : HasExactFormDivisorGe (k := k) G' := by
  obtain ⟨g, hg, hF⟩ := h
  exact ⟨g, hg, formIn_neg_mono hG hF⟩

theorem exactFormRemovePoint_of_valuationGap (p : ℕ) (hL : ExactFormValuationGap p) : ExactFormRemovePoint p := by
  classical
  intro k F _ _ _ hs G w hp
  constructor
  · rintro ⟨g, hg, hF⟩
    refine ⟨g, hg, ?_⟩
    intro V t ht
    obtain ⟨h', he, hv⟩ := hF V t ht
    refine ⟨h', he, ?_⟩
    simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg, Finsupp.coe_sub, Pi.sub_apply] at hv ⊢
    by_cases hV : V = w
    · subst hV
      obtain ⟨a, ha⟩ := hp
      rw [ha]
      rw [ha, Finsupp.single_eq_same] at hv
      exact hL k F hs V t g ht a h' he hv
    · have h0 : (Finsupp.single w (1 : ℤ)) V = 0 := by
        rw [Finsupp.single_apply, if_neg (Ne.symm hV)]
      simp only [h0, sub_zero] at hv
      exact hv
  · exact exNe_mono (by
      intro V
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      have : (0 : ℤ) ≤ Finsupp.single w 1 V := by
        rw [Finsupp.single_apply]; split_ifs <;> omega
      omega)

theorem goodPairAddCommonPoint_of_removePoint (p l n : ℕ) (h1 : ExactFormRemovePoint p) : GoodPairAddCommonPoint p l n := by
  intro k F _ _ _ hs A B D w hA hB
  unfold NoExactFormTriple
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [not_iff_not]
  set e : ℕ := p * i / n
  have hX : ((p * i : ℕ) : ℤ) • D + (e : ℤ) • (A + Finsupp.single w 1) -
      ((e + 1 : ℕ) : ℤ) • (B + Finsupp.single w 1) =
      (((p * i : ℕ) : ℤ) • D + (e : ℤ) • A - ((e + 1 : ℕ) : ℤ) • B) - Finsupp.single w 1 := by
    push_cast
    simp only [smul_add, add_smul, one_smul]
    abel
  rw [hX]
  apply h1 k F hs
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, hA, hB, smul_eq_mul]
  push_cast
  exact ⟨i * D w, by ring⟩

theorem noGoodPairOfExactForm_holds (p l n : ℕ) : NoGoodPairOfExactForm p l n := by
  intro k F _ _ _ hs hpn hl D hTh A B hRP _ hG
  have hp1 : 1 < p := hs.2.2.1.one_lt
  have h1 := hG 1 (by omega) (by omega) (by
    intro hd; have := Nat.le_of_dvd one_pos hd; omega)
  apply h1
  have he : p * 1 / n = 0 := Nat.div_eq_of_lt (by omega)
  rw [he]
  refine exNe_mono ?_ hTh
  intro V
  have hB := hRP.2.1 V
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at hB ⊢
  push_cast
  simp only [mul_one, zero_mul, add_zero, one_mul]
  omega

theorem exact_form_basic_properties_of_inputs (p l n : ℕ) (h : ExactFormInputs p) : ExactFormBasicProperties p l n :=
  ⟨h.w0, exactFormRemovePoint_of_valuationGap p h.w1l, goodPairAddCommonPoint_of_removePoint p l n (exactFormRemovePoint_of_valuationGap p h.w1l), noGoodPairOfExactForm_holds p l n, h.w4⟩

end G
end PadicSections
