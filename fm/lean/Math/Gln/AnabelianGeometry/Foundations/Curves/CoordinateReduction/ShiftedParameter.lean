import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoordinateReduction.CoefficientLinearity

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem zpow_right_injective_of_pos_of_lt_one {G : Type} [LinearOrderedCommGroupWithZero G] {a : G} (h0 : 0 < a) (h1 : a < 1)
    {n m : ℤ} (h : a ^ n = a ^ m) : n = m := by
  have ha : a ≠ 0 := h0.ne'
  have e : a ^ (n - m) = 1 := by rw [zpow_sub₀ ha, h, div_self (zpow_ne_zero _ ha)]
  have i1 := (zpow_le_one_iff_right_of_lt_one₀ h0 h1).1 e.le
  have i2 : ¬ (0 < n - m) := fun hp => by
    have := (zpow_lt_one_iff_right_of_lt_one₀ h0 h1).2 hp
    rw [e] at this; exact lt_irrefl _ this
  omega

theorem exponent_nonneg_of_valuation_eq_zpow_of_mem {V : C.CurvePlace₂} {π f : C.F} (hπ : B.IsUnif V π) {n : ℤ}
    (hv : V.1.valuation f = V.1.valuation π ^ n) (hf : f ∈ V.1) : 0 ≤ n := by
  have h0 : 0 < V.1.valuation π := zero_lt_iff.2 (B.Voc_unif_ne_zero V hπ)
  rw [← zpow_le_one_iff_right_of_lt_one₀ h0 hπ.1, ← hv]
  exact (V.1.valuation_le_one_iff f).2 hf

theorem exponent_pos_of_valuation_eq_zpow_of_lt_one {V : C.CurvePlace₂} {π f : C.F} (hπ : B.IsUnif V π) {n : ℤ}
    (hv : V.1.valuation f = V.1.valuation π ^ n) (hf : V.1.valuation f < 1) : 0 < n := by
  have h0 : 0 < V.1.valuation π := zero_lt_iff.2 (B.Voc_unif_ne_zero V hπ)
  rw [← zpow_lt_one_iff_right_of_lt_one₀ h0 hπ.1, ← hv]
  exact hf

theorem mapDomain_apply_eq_sum_ite {α : Type} (rp : α → α) (D : α →₀ ℤ) (y : α) :
    (Finsupp.mapDomain rp D) y = ∑ a ∈ D.support, if rp a = y then D a else 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun a _ => ?_
  show (Finsupp.single (rp a) (D a)) y = _
  rw [Finsupp.single_apply]

theorem coordinate_reduction_uniformizer (hc : C.HasLaurentCoefficients)
    (hdiv : ∀ f : C.F, f ≠ 0 → ∃ D : C.Dv, B.IsDivOf Ω C.F f D)
    (hunif : ∀ V : C.CurvePlace₂, ∃ π : C.F, B.IsUnif V π)
    {L0 : IntermediateField K Ω} {s : Sp Ω} {u : ValuationSubring C.F} {rd : u →+* C.F}
    {rp : C.CurvePlace₂ → C.CurvePlace₂} (hR : C.IsCurveReductionAlong L0 s u rd rp) (x : C.CurvePlace₂) {t : C.F} (htL : t ∈ C.FunctionSubfieldOver L0)
    (hty : t ∈ (rp x).1) (hu : B.IsUnif (rp x) (t - algebraMap Ω C.F (C.vl (rp x) t))) :
    ∃ hτ : t - algebraMap Ω C.F (C.vl x t) ∈ u,
      rd ⟨_, hτ⟩ = t - algebraMap Ω C.F (C.vl (rp x) t) ∧
      s.SpecializesTo₂ (C.vl x t) (C.vl (rp x) t) ∧
      B.IsUnif x (t - algebraMap Ω C.F (C.vl x t)) ∧
      (∀ x' : C.CurvePlace₂, rp x' = rp x → t - algebraMap Ω C.F (C.vl x t) ∈ x'.1) ∧
      (∀ x' : C.CurvePlace₂, rp x' = rp x → x' ≠ x → x'.1.valuation (t - algebraMap Ω C.F (C.vl x t)) = 1) ∧
      ∀ x' : C.CurvePlace₂, rp x' = rp x → C.vl x' t = C.vl x t → x' = x := by
  obtain ⟨-, -, h3, h4, -, h6, h7, h8, -⟩ := hR
  set y := rp x with hy
  set c := C.vl x t with hcdef
  have hover : ∀ x', rp x' = y → t ∈ x'.1 ∧ C.vl x' t ∈ s.w := by
    intro x' hx'
    exact h6 x' t htL (by rw [hx']; exact hty)
  obtain ⟨htu, hrdt⟩ := h4 t htL
  have hT := (h8 ⟨t, htu⟩ y fun x' hx' => (hover x' hx').1).2 x rfl
  simp only [hrdt] at hT
  obtain ⟨hcw, hρ⟩ := hT
  obtain ⟨hcu, hrdc⟩ := h3 c hcw
  have hτu : t - algebraMap Ω C.F c ∈ u := u.sub_mem htu hcu
  have hrdτ : rd ⟨_, hτu⟩ = t - algebraMap Ω C.F (C.vl y t) := by
    have : (⟨t - algebraMap Ω C.F c, hτu⟩ : u) = ⟨t, htu⟩ - ⟨_, hcu⟩ := rfl
    rw [this, map_sub, hrdt, hrdc, hρ]
  have hτy0 : t - algebraMap Ω C.F (C.vl y t) ≠ 0 := ne_zero_of_isUnif₁₀ y hu
  have hτ0 : t - algebraMap Ω C.F c ≠ 0 := by
    intro h0
    apply hτy0
    rw [← hrdτ]
    have : (⟨t - algebraMap Ω C.F c, hτu⟩ : u) = 0 := Subtype.ext h0
    rw [this, map_zero]
  obtain ⟨Df, hDf⟩ := hdiv _ hτ0
  obtain ⟨Dr, hDr⟩ := hdiv _ hτy0
  have hmap := h7 ⟨_, hτu⟩ Df Dr (by rw [hrdτ]; exact hτy0) hDf (by rw [hrdτ]; exact hDr)
  have hy1 : Dr y = 1 := by
    have hv := hDr y _ hu
    have h0 : 0 < y.1.valuation (t - algebraMap Ω C.F (C.vl y t)) :=
      zero_lt_iff.2 (B.Voc_unif_ne_zero y hu)
    have : y.1.valuation (t - algebraMap Ω C.F (C.vl y t)) ^ (1 : ℤ) =
        y.1.valuation (t - algebraMap Ω C.F (C.vl y t)) ^ Dr y := by rw [zpow_one]; exact hv
    exact (zpow_right_injective_of_pos_of_lt_one h0 hu.1 this).symm
  rw [hmap, mapDomain_apply_eq_sum_ite] at hy1
  have hτmem : ∀ x', rp x' = y → t - algebraMap Ω C.F c ∈ x'.1 := fun x' hx' =>
    x'.1.sub_mem (hover x' hx').1 (x'.2.1 c)
  have hnn : ∀ a, 0 ≤ (if rp a = y then Df a else 0) := by
    intro a
    split_ifs with ha
    · obtain ⟨π, hπ⟩ := hunif a
      exact exponent_nonneg_of_valuation_eq_zpow_of_mem hπ (hDf a π hπ) (hτmem a ha)
    · exact le_rfl
  obtain ⟨πx, hπx⟩ := hunif x
  have hxlt : x.1.valuation (t - algebraMap Ω C.F c) < 1 :=
    valuation_sub_placeValue_lt_one₅ hc hπx (hover x rfl).1
  have hxpos : 0 < Df x := exponent_pos_of_valuation_eq_zpow_of_lt_one hπx (hDf x πx hπx) hxlt
  have hxS : x ∈ Df.support := Finsupp.mem_support_iff.2 hxpos.ne'
  have hxle : Df x ≤ 1 := by
    have := Finset.single_le_sum (fun a _ => hnn a) hxS
    rw [if_pos rfl] at this
    rw [← hy1]; exact this
  have hx1 : Df x = 1 := le_antisymm hxle hxpos
  have hzero : ∀ x', rp x' = y → x' ≠ x → Df x' = 0 := by
    intro x' hx' hne
    obtain ⟨π, hπ⟩ := hunif x'
    have h0 := exponent_nonneg_of_valuation_eq_zpow_of_mem hπ (hDf x' π hπ) (hτmem x' hx')
    by_contra hne0
    have hpos : 0 < Df x' := lt_of_le_of_ne h0 (Ne.symm hne0)
    have hS : x' ∈ Df.support := Finsupp.mem_support_iff.2 hne0
    have hsub : ({x, x'} : Finset C.CurvePlace₂) ⊆ Df.support := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hxS
      · exact hS
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hnn a)
    rw [Finset.sum_pair (Ne.symm hne), if_pos rfl, if_pos hx'] at this
    have h2 : Df x + Df x' ≤ 1 := le_of_le_of_eq this (by convert hy1)
    omega
  refine ⟨hτu, hrdτ, ⟨hcw, hρ⟩, ?_, hτmem, ?_, ?_⟩
  · have hv := hDf x πx hπx
    rw [hx1, zpow_one] at hv
    refine ⟨by rw [hv]; exact hπx.1, fun a ha => by rw [hv]; exact hπx.2 a ha⟩
  · intro x' hx' hne
    obtain ⟨π, hπ⟩ := hunif x'
    rw [hDf x' π hπ, hzero x' hx' hne, zpow_zero]
  · intro x' hx' hvl
    by_contra hne
    obtain ⟨π, hπ⟩ := hunif x'
    have hlt : x'.1.valuation (t - algebraMap Ω C.F c) < 1 := by
      rw [← hvl]; exact valuation_sub_placeValue_lt_one₅ hc hπ (hover x' hx').1
    have := exponent_pos_of_valuation_eq_zpow_of_lt_one hπ (hDf x' π hπ) hlt
    rw [hzero x' hx' hne] at this
    exact lt_irrefl _ this

end Cv

end PadicSections.G.ThetaVarieties
