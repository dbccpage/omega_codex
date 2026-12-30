import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.DistinctResidues

noncomputable section

namespace PadicSections
namespace G
namespace MoebiusValueReduction

open GenusZeroSpecialisation HR MoebiusChainField MoebiusPointInjective

variable {K : Type} [Field K] (u : ValuationSubring (HE.Cl K))

theorem res_inv_eq_zero_of_not_mem (c : HE.Cl K) (hc : c ∉ u) : ∃ h : c⁻¹ ∈ u, res u c⁻¹ h = 0 := by
  have hi : c⁻¹ ∈ u := (u.mem_or_inv_mem c).resolve_left hc
  refine ⟨hi, ?_⟩
  by_contra h0
  obtain ⟨h2, -⟩ := invMem u c⁻¹ hi h0
  rw [inv_inv] at h2
  exact hc h2

theorem notMem (x y : HE.Cl K) (hx : x ∈ u) (hy : y ∈ u) (hy1 : y ≠ 0) (hx0 : res u x hx ≠ 0)
    (hy0 : res u y hy = 0) : x / y ∉ u := by
  intro h
  have e : x = x / y * y := by field_simp
  have hm : x / y * y ∈ u := mul_mem h hy
  have := resMul u (x / y) y h hy hm
  rw [hy0, mul_zero, ← resEq u e hx hm] at this
  exact hx0 this

theorem oneSub (c d : HE.Cl K) (hc : c ∉ u) (hd : d ∈ u) :
    ∃ h : 1 - d * c⁻¹ ∈ u, res u (1 - d * c⁻¹) h = 1 := by
  obtain ⟨hi, hr⟩ := res_inv_eq_zero_of_not_mem u c hc
  have hm : d * c⁻¹ ∈ u := mul_mem hd hi
  have h1 : 1 - d * c⁻¹ ∈ u := u.sub_mem u.one_mem hm
  refine ⟨h1, ?_⟩
  rw [resSub u 1 (d * c⁻¹) u.one_mem hm h1, resMul u d c⁻¹ hd hi hm, hr, mul_zero, sub_zero, resOne]

theorem c_ne (c : HE.Cl K) (hc : c ∉ u) (b : HE.Cl K) (hb : b ∈ u) : c ≠ b := by
  rintro rfl; exact hc hb

theorem resNeOf (a b : HE.Cl K) (ha : a ∈ u) (hb : b ∈ u) (h : redPt u (some a) ≠ redPt u (some b)) :
    res u a ha ≠ res u b hb := by
  intro e; apply h; rw [redSome u a ha, redSome u b hb, e]

theorem reduction_moebiusPoint_of_any_point {al be : Option (HE.Cl K)} (ha : ∀ a, al = some a → a ∈ u)
    (hb : ∀ b, be = some b → b ∈ u) (hr : redPt u al ≠ redPt u be) (v : Option (HE.Cl K)) :
    redPt u (moebiusPoint al be v) = moebiusPoint (redPt u al) (redPt u be) (redPt u v) := by
  have hN : redPt u (none : Option (HE.Cl K)) = none := rfl
  rcases al with _ | a <;> rcases be with _ | b
  · exact absurd rfl hr
  · have hb := hb b rfl
    rw [redSome u b hb, hN]
    rcases v with _ | c
    · simp only [moebiusPoint]
      rw [redSome u 0 u.zero_mem, resZero]
      rfl
    · by_cases hc : c ∈ u
      · rw [redSome u c hc]
        by_cases hcb : c = b
        · subst hcb
          simp [moebiusPoint, redPt]
        · have hcb0 : c - b ≠ 0 := sub_ne_zero.2 hcb
          by_cases hrr : res u c hc = res u b hb
          · have h0 : res u (c - b) (u.sub_mem hc hb) = 0 := by
              rw [resSub u c b hc hb, hrr, sub_self]
            have hn := notMem u 1 (c - b) u.one_mem (u.sub_mem hc hb) hcb0 (by rw [resOne]; exact one_ne_zero) h0
            simp only [moebiusPoint, if_neg hcb, if_pos hrr]
            rw [redNot u _ hn]
          · have h0 : res u (c - b) (u.sub_mem hc hb) ≠ 0 := by
              rw [resSub u c b hc hb, sub_ne_zero]; exact hrr
            obtain ⟨hm, hr2⟩ := divMem u 1 (c - b) u.one_mem (u.sub_mem hc hb) h0
            simp only [moebiusPoint, if_neg hcb, if_neg hrr]
            rw [redSome u _ hm, hr2, resOne, resSub u c b hc hb]
      · rw [redNot u c hc]
        have hcb := c_ne u c hc b hb
        have hc0 : c ≠ 0 := c_ne u c hc 0 u.zero_mem
        obtain ⟨hi, hri⟩ := res_inv_eq_zero_of_not_mem u c hc
        obtain ⟨h1, hr1⟩ := oneSub u c b hc hb
        obtain ⟨hm, hr2⟩ := divMem u c⁻¹ (1 - b * c⁻¹) hi h1 (by rw [hr1]; exact one_ne_zero)
        have e : 1 / (c - b) = c⁻¹ / (1 - b * c⁻¹) := by
          have : c - b ≠ 0 := sub_ne_zero.2 hcb
          field_simp
        simp only [moebiusPoint, if_neg hcb]
        rw [e, redSome u _ hm, hr2, hri, zero_div]
  · have ha := ha a rfl
    rw [redSome u a ha, hN]
    rcases v with _ | c
    · simp [moebiusPoint, redPt]
    · by_cases hc : c ∈ u
      · rw [redSome u c hc]
        simp only [moebiusPoint]
        rw [redSome u _ (u.sub_mem hc ha), resSub u c a hc ha]
      · rw [redNot u c hc]
        have hn : c - a ∉ u := fun h => hc (by simpa using add_mem h ha)
        simp only [moebiusPoint]
        rw [redNot u _ hn]
  · have ha := ha a rfl
    have hb := hb b rfl
    have hab := resNeOf u a b ha hb hr
    rw [redSome u a ha, redSome u b hb]
    rcases v with _ | c
    · simp only [moebiusPoint]
      rw [redSome u 1 u.one_mem, resOne, hN]
    · by_cases hc : c ∈ u
      · rw [redSome u c hc]
        by_cases hcb : c = b
        · subst hcb
          simp [moebiusPoint, redPt]
        · have hcb0 : c - b ≠ 0 := sub_ne_zero.2 hcb
          by_cases hrr : res u c hc = res u b hb
          · have h0 : res u (c - b) (u.sub_mem hc hb) = 0 := by
              rw [resSub u c b hc hb, hrr, sub_self]
            have hx0 : res u (c - a) (u.sub_mem hc ha) ≠ 0 := by
              rw [resSub u c a hc ha, hrr, sub_ne_zero]; exact Ne.symm hab
            have hn := notMem u (c - a) (c - b) (u.sub_mem hc ha) (u.sub_mem hc hb) hcb0 hx0 h0
            simp only [moebiusPoint, if_neg hcb, if_pos hrr]
            rw [redNot u _ hn]
          · have h0 : res u (c - b) (u.sub_mem hc hb) ≠ 0 := by
              rw [resSub u c b hc hb, sub_ne_zero]; exact hrr
            obtain ⟨hm, hr2⟩ := divMem u (c - a) (c - b) (u.sub_mem hc ha) (u.sub_mem hc hb) h0
            simp only [moebiusPoint, if_neg hcb, if_neg hrr]
            rw [redSome u _ hm, hr2, resSub u c a hc ha, resSub u c b hc hb]
      · rw [redNot u c hc]
        have hcb := c_ne u c hc b hb
        have hc0 : c ≠ 0 := c_ne u c hc 0 u.zero_mem
        obtain ⟨ha1, hra⟩ := oneSub u c a hc ha
        obtain ⟨h1, hr1⟩ := oneSub u c b hc hb
        obtain ⟨hm, hr2⟩ := divMem u (1 - a * c⁻¹) (1 - b * c⁻¹) ha1 h1 (by rw [hr1]; exact one_ne_zero)
        have e : (c - a) / (c - b) = (1 - a * c⁻¹) / (1 - b * c⁻¹) := by
          have : c - b ≠ 0 := sub_ne_zero.2 hcb
          field_simp
        simp only [moebiusPoint, if_neg hcb]
        rw [e, redSome u _ hm, hr2, hra, hr1, div_one]

end MoebiusValueReduction
end G
end PadicSections
