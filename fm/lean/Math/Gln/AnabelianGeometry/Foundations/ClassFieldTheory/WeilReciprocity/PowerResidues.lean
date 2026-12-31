import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WeilReciprocity.Part01
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.ZerosAndPoles

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots B HR OrderBoundAtPoint RamifiedWittVectors EulerProductAndPowerSums AffineCurveCorrespondences

def WRa : Prop := ∀ (ka L : Type) [Field ka] [Finite ka] [Field L] [Algebra ka L], B.IsFunField ka L →
  ∀ (G s : L) (n a : B.HPlace ka L → ka), G ≠ 0 → s ≠ 0 → Disjoint (dvF ka G).support (dvF ka s).support →
    (∀ z ∈ (dvF ka G).support, z.deg = 1) →
    (∀ x ∈ (dvF ka s).support, Og x (G ^ ((Nat.card ka ^ x.deg - 1) / (Nat.card ka - 1)) - algebraMap ka L (n x)) 1) →
    (∀ z ∈ (dvF ka G).support, Og z (s - algebraMap ka L (a z)) 1) →
    ∏ x ∈ (dvF ka s).support, n x ^ dvF ka s x = ∏ z ∈ (dvF ka G).support, a z ^ dvF ka G z

def WeakApproximationByConstants : Prop := ∀ (ka L : Type) [Field ka] [Finite ka] [Field L] [Algebra ka L], B.IsFunField ka L →
  ∀ (P : Finset (B.HPlace ka L)) (b : B.HPlace ka L → ka), (∀ z ∈ P, b z ≠ 0) →
    ∃ s : L, s ≠ 0 ∧ ∀ z ∈ P, Og z (s - algebraMap ka L (b z)) 1

theorem eq_zero_of_zpow_eq_one_of_lt_one₄ {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (a : Γ) (ha : a < 1) (n : ℤ) (h : a ^ n = 1) :
    n = 0 := by
  by_contra hn
  by_cases ha0 : a = 0
  · rw [ha0, zero_zpow n hn] at h; exact zero_ne_one h
  have hpos : 0 < a := zero_lt_iff.mpr ha0
  rcases lt_or_gt_of_ne hn with hneg | hgt
  · have hm : (-n).toNat ≠ 0 := by omega
    have h1 : a ^ (-n).toNat < 1 := pow_lt_one₀ (le_of_lt hpos) ha hm
    have h2 : a ^ n = (a ^ (-n).toNat)⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]
    rw [h2] at h
    have h3 : 1 < (a ^ (-n).toNat)⁻¹ := (one_lt_inv₀ (pow_pos hpos _)).mpr h1
    rw [h] at h3; exact lt_irrefl _ h3
  · have hm : n.toNat ≠ 0 := by omega
    have h1 : a ^ n.toNat < 1 := pow_lt_one₀ (le_of_lt hpos) ha hm
    have h2 : a ^ n = a ^ n.toNat := by rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [h2] at h; rw [h] at h1; exact lt_irrefl _ h1

section
variable {ka L : Type} [Field ka] [Field L] [Algebra ka L]

theorem isDivOf_functionDivisor_of_ne_zero (hL : B.IsFunField ka L) {s : L} (hs : s ≠ 0) : B.IsDivOf ka L s (dvF ka s) := by
  have hex : ∃ D : B.HDiv ka L, B.IsDivOf ka L s D := CapCntZ.div_exists hL hs
  unfold dvF
  rw [dif_pos hex]
  exact hex.choose_spec

theorem valuation_const_eq_one_of_ne_zero₄ (z : B.HPlace ka L) (c : ka) (hc : c ≠ 0) : z.1.valuation (algebraMap ka L c) = 1 := by
  have h1 : z.1.valuation (algebraMap ka L c) ≤ 1 := (z.1.valuation_le_one_iff _).2 (z.2.1 c)
  have h2 : z.1.valuation (algebraMap ka L c⁻¹) ≤ 1 := (z.1.valuation_le_one_iff _).2 (z.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : z.1.valuation (algebraMap ka L c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).mpr hc
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr h0)).mp h2)

theorem valuation_eq_one_of_order_sub_const_ge_one (hL : B.IsFunField ka L) (z : B.HPlace ka L) (s : L) (c : ka) (hc : c ≠ 0)
    (h : Og z (s - algebraMap ka L c) 1) : z.1.valuation s = 1 := by
  obtain ⟨t, ht, -⟩ := (PadicSections.H.placesDiscreteFiniteDegree_holds ka L hL z).1
  have hlt : z.1.valuation (s - algebraMap ka L c) < 1 := lt_of_le_of_lt (by simpa using h t ht) ht.1
  have hc1 := valuation_const_eq_one_of_ne_zero₄ z c hc
  have : s = algebraMap ka L c + (s - algebraMap ka L c) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [hc1]; exact hlt), hc1]

theorem functionDivisor_eq_zero_of_order_sub_const_ge_one (hL : B.IsFunField ka L) (z : B.HPlace ka L) {s : L} (hs : s ≠ 0) (c : ka) (hc : c ≠ 0)
    (h : Og z (s - algebraMap ka L c) 1) : dvF ka s z = 0 := by
  obtain ⟨t, ht, -⟩ := (PadicSections.H.placesDiscreteFiniteDegree_holds ka L hL z).1
  have h1 := isDivOf_functionDivisor_of_ne_zero hL hs z t ht
  rw [valuation_eq_one_of_order_sub_const_ge_one hL z s c hc h] at h1
  exact eq_zero_of_zpow_eq_one_of_lt_one₄ _ ht.1 _ h1.symm

end

section
variable {ka L k : Type} [Field ka] [Finite ka] [Field L] [Algebra ka L] [Field k] [Algebra ka k]

theorem modEq_functionDivisor_card_sub_one (hW : WRa) (hA : WeakApproximationByConstants) (hL : B.IsFunField ka L) (Z T' : Finset (B.HPlace ka L))
    (hTZ : Disjoint T' Z) (tb : B.HPlace ka L → k) (e : B.HPlace ka L → ℕ)
    (hCB : ∀ (s : L) (a : B.HPlace ka L → kaˣ), U1 Z 1 s → (∀ z ∈ T', Og z (s - algebraMap ka L (a z)) 1) →
      ∏ x ∈ (dvF ka s).support, tb x ^ dvF ka s x = ∏ z ∈ T', algebraMap ka k (a z) ^ e z)
    (G : L) (hG : G ≠ 0) (hGr : ∀ z ∈ (dvF ka G).support, z.deg = 1) (n : B.HPlace ka L → ka)
    (hn : ∀ x, x ∉ Z → x ∉ T' → x ∉ (dvF ka G).support → tb x = algebraMap ka k (n x) ∧
      Og x (G ^ ((Nat.card ka ^ x.deg - 1) / (Nat.card ka - 1)) - algebraMap ka L (n x)) 1) :
    ∀ z₀ ∈ T', (e z₀ : ℤ) ≡ dvF ka G z₀ [ZMOD ((Nat.card ka - 1 : ℕ) : ℤ)] := by
  intro z₀ hz₀
  haveI := Fintype.ofFinite ka
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := kaˣ)
  have hord : orderOf γ = Nat.card ka - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card, Fintype.card_units,
      Nat.card_eq_fintype_card]
  let b : B.HPlace ka L → ka := fun z => if z = z₀ then (γ : ka) else 1
  have hb : ∀ z, b z ≠ 0 := by
    intro z; by_cases h : z = z₀
    · simp [b, h]
    · simp [b, h]
  let P := Z ∪ T' ∪ (dvF ka G).support
  obtain ⟨s, hs0, hsP⟩ := hA ka L hL P b (fun z _ => hb z)
  have hsU : ∀ z ∈ P, dvF ka s z = 0 := fun z hz => functionDivisor_eq_zero_of_order_sub_const_ge_one hL z hs0 (b z) (hb z) (hsP z hz)
  have hnP : ∀ x ∈ (dvF ka s).support, x ∉ P := by
    intro x hx hxP
    exact (Finsupp.mem_support_iff.mp hx) (hsU x hxP)
  have hPm : ∀ x, x ∉ P → x ∉ Z ∧ x ∉ T' ∧ x ∉ (dvF ka G).support := by
    intro x hx
    simp only [P, Finset.mem_union, not_or] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  let a : B.HPlace ka L → kaˣ := fun z => if z = z₀ then γ else 1
  have hab : ∀ z, ((a z : kaˣ) : ka) = b z := by
    intro z; by_cases h : z = z₀
    · simp [a, b, h]
    · simp [a, b, h]
  have hU1 : U1 Z 1 s := by
    refine ⟨hs0, fun z hz => ?_⟩
    have hz' : z ≠ z₀ := fun h => Finset.disjoint_left.mp hTZ (h ▸ hz₀) hz
    have := hsP z (by simp [P, hz])
    simpa [b, hz'] using this
  have h1 := hCB s a hU1 (fun z hz => by rw [hab]; exact hsP z (by simp [P, hz]))
  have hR : ∏ z ∈ T', algebraMap ka k (a z) ^ e z = algebraMap ka k (γ : ka) ^ e z₀ := by
    rw [Finset.prod_eq_single z₀ (fun z _ hne => by simp [a, hne]) (fun h => absurd hz₀ h)]
    simp [a]
  have hLq : ∏ x ∈ (dvF ka s).support, tb x ^ dvF ka s x =
      algebraMap ka k (∏ x ∈ (dvF ka s).support, n x ^ dvF ka s x) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun x hx => ?_
    obtain ⟨hx1, hx2, hx3⟩ := hPm x (hnP x hx)
    rw [(hn x hx1 hx2 hx3).1, map_zpow₀]
  have hdis : Disjoint (dvF ka G).support (dvF ka s).support := by
    refine Finset.disjoint_left.mpr fun z hzG hzs => ?_
    exact hnP z hzs (by simp [P, hzG])
  have hWa := hW ka L hL G s n b hG hs0 hdis hGr
    (fun x hx => by obtain ⟨hx1, hx2, hx3⟩ := hPm x (hnP x hx); exact (hn x hx1 hx2 hx3).2)
    (fun z hz => hsP z (by simp [P, hz]))
  have hRG : ∏ z ∈ (dvF ka G).support, b z ^ dvF ka G z = (γ : ka) ^ dvF ka G z₀ := by
    rw [Finset.prod_eq_single z₀ (fun z _ hne => by simp [b, hne])
      (fun h => by rw [Finsupp.notMem_support_iff.mp h, zpow_zero])]
    simp [b]
  rw [hLq, hR, hWa, hRG] at h1
  have h2 : (γ : ka) ^ dvF ka G z₀ = (γ : ka) ^ ((e z₀ : ℕ) : ℤ) := by
    rw [zpow_natCast]
    exact (algebraMap ka k).injective (by rw [map_pow]; exact h1)
  have h3 : γ ^ ((e z₀ : ℤ) - dvF ka G z₀) = 1 := by
    apply Units.ext
    rw [Units.val_zpow_eq_zpow_val, Units.val_one, zpow_sub₀ (Units.ne_zero γ), ← h2, div_self]
    exact zpow_ne_zero _ (Units.ne_zero γ)
  have h4 := orderOf_dvd_iff_zpow_eq_one.mpr h3
  rw [hord] at h4
  rw [Int.modEq_iff_dvd]
  have := dvd_neg.mpr h4
  simpa using this

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
