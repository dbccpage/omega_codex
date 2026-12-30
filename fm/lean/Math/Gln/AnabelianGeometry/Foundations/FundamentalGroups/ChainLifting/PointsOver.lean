import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.DistinctResidues

noncomputable section

namespace PadicSections
namespace G
namespace MoebiusPointReduction

open GenusZeroSpecialisation HR MoebiusChainField MoebiusPointInjective

variable {K : Type} [Field K] {u : ValuationSubring (HE.Cl K)}

theorem reduction_moebiusPoint_of_mem {S : Set (Option (HE.Cl K))} (hS : Inv u S) {al be s : Option (HE.Cl K)}
    (hal : al ∈ S) (hbe : be ∈ S) (hs : s ∈ S) (hne : al ≠ be) :
    redPt u (moebiusPoint al be s) = moebiusPoint (redPt u al) (redPt u be) (redPt u s) := by
  have hN : redPt u (none : Option (HE.Cl K)) = none := rfl
  rcases al with _ | a <;> rcases be with _ | b
  · exact absurd rfl hne
  · have hb := memU hS hbe
    rw [redSome u b hb, hN]
    rcases s with _ | c
    · simp only [moebiusPoint]
      rw [redSome u 0 u.zero_mem, resZero]
      rfl
    · have hc := memU hS hs
      rw [redSome u c hc]
      by_cases hcb : c = b
      · subst hcb
        simp [moebiusPoint, redPt]
      · have h0 := resNe hS hs hbe hcb
        have hne' : res u c hc ≠ res u b hb := by
          rwa [resSub u c b hc hb, sub_ne_zero] at h0
        obtain ⟨hm, hr⟩ := divMem u 1 (c - b) u.one_mem (u.sub_mem hc hb) h0
        simp only [moebiusPoint, if_neg hcb, if_neg hne']
        rw [redSome u _ hm, hr, resOne, resSub u c b hc hb]
  · have ha := memU hS hal
    rw [redSome u a ha, hN]
    rcases s with _ | c
    · simp [moebiusPoint, redPt]
    · have hc := memU hS hs
      rw [redSome u c hc]
      simp only [moebiusPoint]
      rw [redSome u _ (u.sub_mem hc ha), resSub u c a hc ha]
  · have ha := memU hS hal
    have hb := memU hS hbe
    rw [redSome u a ha, redSome u b hb]
    rcases s with _ | c
    · simp only [moebiusPoint]
      rw [redSome u 1 u.one_mem, resOne, hN]
    · have hc := memU hS hs
      rw [redSome u c hc]
      by_cases hcb : c = b
      · subst hcb
        simp [moebiusPoint, redPt]
      · have h0 := resNe hS hs hbe hcb
        have hne' : res u c hc ≠ res u b hb := by
          rwa [resSub u c b hc hb, sub_ne_zero] at h0
        obtain ⟨hm, hr⟩ := divMem u (c - a) (c - b) (u.sub_mem hc ha) (u.sub_mem hc hb) h0
        simp only [moebiusPoint, if_neg hcb, if_neg hne']
        rw [redSome u _ hm, hr, resSub u c a hc ha, resSub u c b hc hb]

section Ovr
variable {S : Set (Option (HE.Cl K))} {al be : Option (HE.Cl K)}

theorem redNe (hS : Inv u S) (hal : al ∈ S) (hbe : be ∈ S) (hne : al ≠ be) :
    redPt u al ≠ redPt u be := fun e => hne (hS.2 hal hbe e)

theorem vMem (hS : Inv u S) (hal : al ∈ S) (hbe : be ∈ S) (hne : al ≠ be) {s : Option (HE.Cl K)}
    (hs : s ∈ S) {v : HE.Cl K} (hv : moebiusPoint al be s = some v) : v ∈ u := by
  by_contra h
  have e := reduction_moebiusPoint_of_mem hS hal hbe hs hne
  rw [hv, redNot u v h, ← moebiusPoint_right_eq_infty (redPt u al) (redPt u be) (redNe hS hal hbe hne)] at e
  have e2 := moebiusPoint_injective _ _ (redNe hS hal hbe hne) _ _ e
  have : s = be := hS.2 hs hbe e2.symm
  rw [this, moebiusPoint_right_eq_infty al be hne] at hv
  exact absurd hv (by simp)

theorem vZero (hS : Inv u S) (hal : al ∈ S) (hbe : be ∈ S) (hne : al ≠ be) {s : Option (HE.Cl K)}
    (hs : s ∈ S) {v : HE.Cl K} (hv : moebiusPoint al be s = some v) (hm : v ∈ u) (h0 : res u v hm = 0) :
    v = 0 := by
  have e := reduction_moebiusPoint_of_mem hS hal hbe hs hne
  rw [hv, redSome u v hm, h0, ← moebiusPoint_left_eq_zero (redPt u al) (redPt u be) (redNe hS hal hbe hne)] at e
  have e2 := moebiusPoint_injective _ _ (redNe hS hal hbe hne) _ _ e
  have : s = al := hS.2 hs hal e2.symm
  rw [this, moebiusPoint_left_eq_zero al be hne] at hv
  simpa using hv.symm

theorem ptOf {l : ℕ} {c : HE.Cl K} (h : some c ∈ ovr l al be S) :
    ∃ s ∈ S, moebiusPoint al be s = some (c ^ l) := by
  rcases h with ⟨h1, -⟩ | ⟨c', h1, hs⟩
  · exact absurd h1 (by simp)
  · rw [Option.some.injEq] at h1
    subst h1
    exact hs

end Ovr

end MoebiusPointReduction
end G
end PadicSections
