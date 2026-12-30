import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.ValueOfUnit
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.NonconstantElement
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.DivisorPushforward

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem placeReductionFibreCondition_of_gaussUnitDivisorReduces (h2 : GaussUnitDivisorReduces) : PlaceReductionFibreCondition := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC s hs u rd hR rp hrp f y hreg
  have hF : B.IsFunField Ω C.F := hC.1
  haveI hΩ : IsAlgClosed Ω := hU.2.2.1
  have hP2 := h2 p K k Ω hp hU C hC s hs u rd hR rp hrp
  obtain ⟨h1, hloc, h3, -, h5, -⟩ := hR
  have hcu : ∀ a : Ω, algebraMap Ω C.F a ∈ u ↔ a ∈ s.w := fun a => by
    rw [← h1]; rfl
  have rdc : ∀ (a : Ω) (ha : a ∈ s.w),
      rd ⟨_, (hcu a).2 ha⟩ = algebraMap Ω C.F (s.ρ ⟨a, ha⟩) := by
    intro a ha
    obtain ⟨h', e⟩ := h3 a ha
    exact e
  have hdiv : ∀ z : C.F, z ≠ 0 → ∃ D : C.Dv, B.IsDivOf Ω C.F z D :=
    (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1
  have fib : ∀ (g : u) (Dg Drg : C.Dv), rd g ≠ 0 → B.IsDivOf Ω C.F (g : C.F) Dg →
      B.IsDivOf Ω C.F (rd g) Drg → (∀ x, rp x = y → (g : C.F) ∈ x.1) →
      0 ≤ Drg y ∧ ∀ x, rp x = y → C.vl x g = 0 → 0 < Drg y := by
    intro g Dg Drg hg hDg hDrg hgr
    have hm := hP2 g Dg Drg hg hDg hDrg
    have hnn : ∀ x ∈ Dg.support.filter (fun i => rp i = y), 0 ≤ Dg x := fun x hx =>
      (mem_place_iff_nonneg_of_isDivOf₂ hF hDg x).1 (hgr x (Finset.mem_filter.1 hx).2)
    rw [hm, mapDomain_divisor_apply_eq_sum_filter]
    refine ⟨Finset.sum_nonneg hnn, fun x hx hv => ?_⟩
    have hs1 := C.valuation_sub_placeValue_lt_one_of_mem hF hΩ x (hgr x hx)
    rw [hv, map_zero, sub_zero] at hs1
    have hpos := (valuation_lt_one_iff_pos_of_isDivOf hF hDg x).1 hs1
    have hmem : x ∈ Dg.support.filter (fun i => rp i = y) :=
      Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 (ne_of_gt hpos), hx⟩
    exact lt_of_lt_of_le hpos (Finset.single_le_sum hnn hmem)
  have hne0 : ∀ g : u, rd g ≠ 0 → (g : C.F) ≠ 0 := fun g hg h =>
    hg (by rw [show g = 0 from Subtype.ext h, map_zero])
  have KU : ∀ g : u, rd g ≠ 0 → (∀ x, rp x = y → (g : C.F) ∈ x.1) →
      rd g ∈ y.1 ∧ ∀ x, rp x = y → s.SpecializesTo₂ (C.vl x g) (C.vl y (rd g)) := by
    intro g hg hgr
    obtain ⟨Dg, hDg⟩ := hdiv _ (hne0 g hg)
    obtain ⟨Drg, hDrg⟩ := hdiv _ hg
    refine ⟨(mem_place_iff_nonneg_of_isDivOf₂ hF hDrg y).2 (fib g Dg Drg hg hDg hDrg hgr).1, fun x hx => ?_⟩
    have hgx := hgr x hx
    have ha : C.vl x g ∈ s.w := by
      by_contra haw
      have hai : (C.vl x g)⁻¹ ∈ s.w := (s.w.mem_or_inv_mem _).resolve_left haw
      have ha0 : C.vl x g ≠ 0 := fun h => haw (h ▸ zero_mem _)
      let hh : u := g * ⟨_, (hcu _).2 hai⟩ - 1
      have hρ : s.ρ ⟨(C.vl x g)⁻¹, hai⟩ = 0 := by
        rw [specialization_eq_zero_iff_valuation_lt_one]
        change s.w.valuation (C.vl x g)⁻¹ < 1
        rw [map_inv₀]
        have h1' : 1 < s.w.valuation (C.vl x g) := by
          rw [← not_le, s.w.valuation_le_one_iff]; exact haw
        exact inv_lt_one_of_one_lt₀ h1'
      have hrdh : rd hh = -1 := by
        simp only [hh, map_sub, map_mul, map_one, rdc _ hai, hρ, map_zero, mul_zero, zero_sub]
      have hh0 : rd hh ≠ 0 := by rw [hrdh]; exact neg_ne_zero.2 one_ne_zero
      obtain ⟨Dh, hDh⟩ := hdiv _ (hne0 hh hh0)
      have hDrh : B.IsDivOf Ω C.F (rd hh) 0 := by
        rw [hrdh, show (-1 : C.F) = algebraMap Ω C.F (-1) by simp]
        exact isDivOf_algebraMap_zero₈ _ (neg_ne_zero.2 one_ne_zero)
      have hhr : ∀ x', rp x' = y → (hh : C.F) ∈ x'.1 := fun x' hx' =>
        sub_mem (mul_mem (hgr x' hx') (x'.2.1 _)) (one_mem _)
      have hvx : C.vl x hh = 0 := by
        apply C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ x
        rw [map_zero, sub_zero]
        have e : (hh : C.F) = (g - algebraMap Ω C.F (C.vl x g)) *
            algebraMap Ω C.F (C.vl x g)⁻¹ := by
          show (g : C.F) * algebraMap Ω C.F (C.vl x g)⁻¹ - 1 = _
          rw [sub_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one]
        rw [e, map_mul, PadicSections.G.UniformizerValuationBounds.vc x (inv_ne_zero ha0), mul_one]
        exact C.valuation_sub_placeValue_lt_one_of_mem hF hΩ x hgx
      have := (fib hh Dh 0 hh0 hDh hDrh hhr).2 x hx hvx
      simp at this
    refine ⟨ha, ?_⟩
    let kk : u := g - ⟨_, (hcu _).2 ha⟩
    have hrdk : rd kk = rd g - algebraMap Ω C.F (s.ρ ⟨_, ha⟩) := by
      simp only [kk, map_sub, rdc _ ha]
    by_cases hk0 : rd kk = 0
    · rw [hrdk, sub_eq_zero] at hk0
      rw [hk0, C.placeValue_algebraMap₂ hF hΩ y]
    · obtain ⟨Dk, hDk⟩ := hdiv _ (hne0 kk hk0)
      obtain ⟨Drk, hDrk⟩ := hdiv _ hk0
      have hkr : ∀ x', rp x' = y → (kk : C.F) ∈ x'.1 := fun x' hx' =>
        sub_mem (hgr x' hx') (x'.2.1 _)
      have hvk : C.vl x kk = 0 := by
        apply C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ x
        rw [map_zero, sub_zero]
        exact C.valuation_sub_placeValue_lt_one_of_mem hF hΩ x hgx
      have hpos := (fib kk Dk Drk hk0 hDk hDrk hkr).2 x hx hvk
      have hlt := (valuation_lt_one_iff_pos_of_isDivOf hF hDrk y).2 hpos
      rw [hrdk] at hlt
      have hyg : rd g ∈ y.1 := (mem_place_iff_nonneg_of_isDivOf₂ hF hDrg y).2 (fib g Dg Drg hg hDg hDrg hgr).1
      exact (C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ y hlt).symm
  by_cases hf0 : (f : C.F) = 0
  · have e0 : f = 0 := Subtype.ext hf0
    rw [e0, map_zero]
    refine ⟨zero_mem _, fun x hx => ?_⟩
    have e1 : ((0 : u) : C.F) = 0 := rfl
    rw [e1, C.placeValue_zero hF hΩ x, C.placeValue_zero hF hΩ y]
    exact ⟨zero_mem _, map_zero s.ρ⟩
  · obtain ⟨c, hc⟩ := h5 f
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.map_zero, Valuation.zero_iff] at hc
      exact hf0 hc
    have hcw : c ∈ s.w := (hcu c).1 (by
      rw [← ValuationSubring.valuation_le_one_iff, ← hc]
      exact (u.valuation_le_one_iff _).2 f.2)
    have hac : u.valuation (algebraMap Ω C.F c) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc0)
    have hgv : u.valuation ((f : C.F) * algebraMap Ω C.F c⁻¹) = 1 := by
      rw [map_mul, map_inv₀, map_inv₀, hc, mul_inv_cancel₀ hac]
    have hgmem : (f : C.F) * algebraMap Ω C.F c⁻¹ ∈ u := by
      rw [← ValuationSubring.valuation_le_one_iff, hgv]
    let g : u := ⟨_, hgmem⟩
    have hgu : IsUnit g := (u.valuation_eq_one_iff g).2 hgv
    have hg : rd g ≠ 0 := (hgu.map rd).ne_zero
    have hgr : ∀ x, rp x = y → (g : C.F) ∈ x.1 := fun x hx => mul_mem (hreg x hx) (x.2.1 _)
    obtain ⟨hy, hTo⟩ := KU g hg hgr
    have hfg : f = ⟨_, (hcu c).2 hcw⟩ * g := Subtype.ext (by
      show (f : C.F) = algebraMap Ω C.F c * ((f : C.F) * algebraMap Ω C.F c⁻¹)
      rw [map_inv₀, mul_comm (f : C.F), ← mul_assoc,
        mul_inv_cancel₀ ((map_ne_zero _).2 hc0), one_mul])
    have hrdf : rd f = algebraMap Ω C.F (s.ρ ⟨c, hcw⟩) * rd g := by
      rw [hfg, map_mul, rdc]
    refine ⟨by rw [hrdf]; exact mul_mem (y.2.1 _) hy, fun x hx => ?_⟩
    obtain ⟨hw, e⟩ := hTo x hx
    have hvx : C.vl x f = c * C.vl x g := by
      rw [hfg]
      show C.vl x (algebraMap Ω C.F c * g) = _
      rw [C.placeValue_mul₃ hF hΩ x (x.2.1 c) (hgr x hx), C.placeValue_algebraMap₂ hF hΩ x]
    refine ⟨by rw [hvx]; exact mul_mem hcw hw, ?_⟩
    rw [hrdf, C.placeValue_mul₃ hF hΩ y (y.2.1 _) hy, C.placeValue_algebraMap₂ hF hΩ y, ← e, ← map_mul]
    congr 1
    exact Subtype.ext hvx

end PadicSections.G.ThetaVarieties
