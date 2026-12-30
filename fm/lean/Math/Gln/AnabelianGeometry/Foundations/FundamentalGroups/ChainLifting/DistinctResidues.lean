import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.MoebiusCoordinate
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G
namespace MoebiusPointInjective

open GenusZeroSpecialisation HR MoebiusChainField

section Gen
variable {k : Type} [Field k]

theorem moebiusPoint_left_eq_zero (al be : Option k) (h : al ≠ be) : moebiusPoint al be al = some 0 := by
  rcases al with _ | a <;> rcases be with _ | b
  · exact absurd rfl h
  · simp [moebiusPoint]
  · simp [moebiusPoint]
  · have hab : a ≠ b := fun e => h (by rw [e])
    simp [moebiusPoint, hab]

theorem moebiusPoint_right_eq_infty (al be : Option k) (h : al ≠ be) : moebiusPoint al be be = none := by
  rcases al with _ | a <;> rcases be with _ | b
  · exact absurd rfl h
  · simp [moebiusPoint]
  · simp [moebiusPoint]
  · simp [moebiusPoint]

theorem moebiusPoint_injective (al be : Option k) (h : al ≠ be) (s s' : Option k)
    (e : moebiusPoint al be s = moebiusPoint al be s') : s = s' := by
  rcases al with _ | a <;> rcases be with _ | b
  · exact absurd rfl h
  · rcases s with _ | c <;> rcases s' with _ | c'
    · rfl
    · simp only [moebiusPoint] at e
      split_ifs at e with h1 <;> simp_all [sub_eq_zero, eq_comm]
    · simp only [moebiusPoint] at e
      split_ifs at e with h1 <;> simp_all [sub_eq_zero, eq_comm]
    · simp only [moebiusPoint] at e
      split_ifs at e with h1 h2 h2 <;> simp_all
  · rcases s with _ | c <;> rcases s' with _ | c'
    · rfl
    · simp [moebiusPoint] at e
    · simp [moebiusPoint] at e
    · simp only [moebiusPoint, Option.some.injEq, sub_left_inj] at e
      rw [e]
  · have hab : a ≠ b := fun e => h (by rw [e])
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
    rcases s with _ | c <;> rcases s' with _ | c'
    · rfl
    · simp only [moebiusPoint] at e
      split_ifs at e with h1
      all_goals simp only [Option.some.injEq] at e
      have hc : c' - b ≠ 0 := sub_ne_zero.mpr h1
      rw [eq_div_iff hc] at e
      exact absurd (by linear_combination e) hab'
    · simp only [moebiusPoint] at e
      split_ifs at e with h1
      all_goals simp only [Option.some.injEq] at e
      have hc : c - b ≠ 0 := sub_ne_zero.mpr h1
      rw [div_eq_iff hc] at e
      exact absurd (by linear_combination -e) hab'
    · simp only [moebiusPoint] at e
      split_ifs at e with h1 h2 h2
      all_goals simp only [Option.some.injEq] at e
      · rw [h1, h2]
      have hc : c - b ≠ 0 := sub_ne_zero.mpr h1
      have hc' : c' - b ≠ 0 := sub_ne_zero.mpr h2
      rw [div_eq_div_iff hc hc'] at e
      have : (c - c') * (a - b) = 0 := by linear_combination e
      rcases mul_eq_zero.mp this with h3 | h3
      · rw [sub_eq_zero.mp h3]
      · exact absurd h3 hab'

end Gen

section U
variable {K : Type} [Field K] (u : ValuationSubring (HE.Cl K))

theorem resSub (x y : HE.Cl K) (hx : x ∈ u) (hy : y ∈ u) (hxy : x - y ∈ u) :
    res u (x - y) hxy = res u x hx - res u y hy := by
  unfold res; rw [← map_sub]; rfl

theorem resMul (x y : HE.Cl K) (hx : x ∈ u) (hy : y ∈ u) (hxy : x * y ∈ u) :
    res u (x * y) hxy = res u x hx * res u y hy := by
  unfold res; rw [← map_mul]; rfl

theorem resEq {x y : HE.Cl K} (e : x = y) (hx : x ∈ u) (hy : y ∈ u) : res u x hx = res u y hy := by
  subst e; rfl

theorem resZero (h : (0 : HE.Cl K) ∈ u) : res u 0 h = 0 := by
  unfold res; rw [← map_zero (IsLocalRing.residue u)]; rfl

theorem resOne (h : (1 : HE.Cl K) ∈ u) : res u 1 h = 1 := by
  unfold res; rw [← map_one (IsLocalRing.residue u)]; rfl

theorem invMem (x : HE.Cl K) (hx : x ∈ u) (h0 : res u x hx ≠ 0) :
    ∃ h : x⁻¹ ∈ u, res u x⁻¹ h = (res u x hx)⁻¹ := by
  have hu : IsUnit (⟨x, hx⟩ : u) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp h0
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hv' : x * (v : HE.Cl K) = 1 := congrArg Subtype.val hv
  have hc : (v : HE.Cl K) = x⁻¹ := eq_inv_of_mul_eq_one_right hv'
  have hm : x⁻¹ ∈ u := hc ▸ v.2
  refine ⟨hm, ?_⟩
  have hv2 : (⟨x⁻¹, hm⟩ : u) = v := Subtype.ext hc.symm
  have := congrArg (IsLocalRing.residue u) hv
  rw [map_mul, map_one] at this
  unfold res
  rw [hv2]
  exact (eq_inv_of_mul_eq_one_right this)

theorem divMem (x y : HE.Cl K) (hx : x ∈ u) (hy : y ∈ u) (h0 : res u y hy ≠ 0) :
    ∃ h : x / y ∈ u, res u (x / y) h = res u x hx / res u y hy := by
  obtain ⟨hi, hr⟩ := invMem u y hy h0
  have hm : x * y⁻¹ ∈ u := mul_mem hx hi
  refine ⟨by rw [div_eq_mul_inv]; exact hm, ?_⟩
  have := resMul u x y⁻¹ hx hi hm
  rw [hr] at this
  rw [resEq u (div_eq_mul_inv x y) _ hm, this, div_eq_mul_inv]

theorem redSome (c : HE.Cl K) (h : c ∈ u) : redPt u (some c) = some (res u c h) := by
  simp [redPt, h, res]

theorem redNot (c : HE.Cl K) (h : c ∉ u) : redPt u (some c) = none := by
  simp [redPt, h]

def Inv (S : Set (Option (HE.Cl K))) : Prop := none ∈ S ∧ Set.InjOn (redPt u) S

variable {u}

theorem memU {S : Set (Option (HE.Cl K))} (hS : Inv u S) {c : HE.Cl K} (hc : some c ∈ S) : c ∈ u := by
  by_contra h
  have := hS.2 hc hS.1 (by rw [redNot u c h]; rfl)
  exact absurd this (by simp)

theorem resNe {S : Set (Option (HE.Cl K))} (hS : Inv u S) {c b : HE.Cl K} (hc : some c ∈ S)
    (hb : some b ∈ S) (hcb : c ≠ b) : res u (c - b) (u.sub_mem (memU hS hc) (memU hS hb)) ≠ 0 := by
  rw [resSub u c b (memU hS hc) (memU hS hb), sub_ne_zero]
  intro e
  apply hcb
  have := hS.2 hc hb (by rw [redSome u c (memU hS hc), redSome u b (memU hS hb), e])
  simpa using this

end U

end MoebiusPointInjective
end G
end PadicSections
