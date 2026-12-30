import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.PointsOver

noncomputable section

namespace PadicSections
namespace G
namespace KummerPreimageReduction

open GenusZeroSpecialisation HR MoebiusChainField RootLiftingAlongResidue MoebiusPointInjective MoebiusPointReduction

variable {K : Type} [Field K] {u : ValuationSubring (HE.Cl K)} {l : ℕ}
variable {S : Set (Option (HE.Cl K))} {al be : Option (HE.Cl K)}

theorem ptMem (hl : l.Prime) (hS : Inv u S) (hal : al ∈ S) (hbe : be ∈ S) (hne : al ≠ be)
    {c : HE.Cl K} (h : some c ∈ ovr l al be S) : c ∈ u := by
  obtain ⟨s, hs, hv⟩ := ptOf h
  exact memPow u c hl.ne_zero (vMem hS hal hbe hne hs hv)

theorem injOn_reduction_kummer_preimage (hl : l.Prime) (hlu : (l : ClosureResidueField u) ≠ 0) (hS : Inv u S) (hal : al ∈ S) (hbe : be ∈ S)
    (hne : al ≠ be) : Set.InjOn (redPt u) (ovr l al be S) := by
  intro x1 h1 x2 h2 e
  rcases x1 with _ | c1 <;> rcases x2 with _ | c2
  · rfl
  · rw [redSome u c2 (ptMem hl hS hal hbe hne h2)] at e
    exact absurd e (by simp [redPt])
  · rw [redSome u c1 (ptMem hl hS hal hbe hne h1)] at e
    exact absurd e (by simp [redPt])
  · have m1 := ptMem hl hS hal hbe hne h1
    have m2 := ptMem hl hS hal hbe hne h2
    rw [redSome u c1 m1, redSome u c2 m2, Option.some.injEq] at e
    obtain ⟨s1, hs1, hv1⟩ := ptOf h1
    obtain ⟨s2, hs2, hv2⟩ := ptOf h2
    have p1 := u.pow_mem m1 l
    have p2 := u.pow_mem m2 l
    by_cases h0 : res u c1 m1 = 0
    · have z1 : c1 ^ l = 0 := vZero hS hal hbe hne hs1 hv1 p1 (by rw [resPow u c1 m1 l, h0, zero_pow hl.ne_zero])
      have z2 : c2 ^ l = 0 := vZero hS hal hbe hne hs2 hv2 p2 (by rw [resPow u c2 m2 l, ← e, h0, zero_pow hl.ne_zero])
      rw [pow_eq_zero_iff hl.ne_zero] at z1 z2
      rw [z1, z2]
    · have r1 := reduction_moebiusPoint_of_mem hS hal hbe hs1 hne
      have r2 := reduction_moebiusPoint_of_mem hS hal hbe hs2 hne
      rw [hv1, redSome u _ p1, resPow u c1 m1 l] at r1
      rw [hv2, redSome u _ p2, resPow u c2 m2 l, ← e, r1] at r2
      have e2 := moebiusPoint_injective _ _ (redNe hS hal hbe hne) _ _ r2
      have hs : s1 = s2 := hS.2 hs1 hs2 e2
      subst hs
      rw [hv1, Option.some.injEq] at hv2
      have hc2 : c2 ≠ 0 := by
        rintro rfl
        apply h0
        rw [e, resZero]
      have h0' : res u c2 m2 ≠ 0 := by rwa [← e]
      obtain ⟨hm, hr⟩ := divMem u c1 c2 m1 m2 h0'
      have hp : (c1 / c2) ^ l = 1 := by
        rw [div_pow, hv2, div_self (pow_ne_zero l hc2)]
      have hq := eqOne u hl hlu (c1 / c2) hm hp (by rw [hr, e, div_self h0'])
      rw [div_eq_one_iff_eq hc2] at hq
      rw [hq]

theorem image_reduction_kummer_preimage (hl : l.Prime) (hlu : (l : ClosureResidueField u) ≠ 0) (hS : Inv u S) (hal : al ∈ S) (hbe : be ∈ S)
    (hne : al ≠ be) :
    redPt u '' ovr l al be S = ovr l (redPt u al) (redPt u be) (redPt u '' S) := by
  have hN : redPt u (none : Option (HE.Cl K)) = none := rfl
  have hrn := redNe hS hal hbe hne
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases y with _ | c
    · exact Or.inl ⟨hN, redPt u be, Set.mem_image_of_mem _ hbe, moebiusPoint_right_eq_infty _ _ hrn⟩
    · have m := ptMem hl hS hal hbe hne hy
      obtain ⟨s, hs, hv⟩ := ptOf hy
      refine Or.inr ⟨res u c m, redSome u c m, redPt u s, Set.mem_image_of_mem _ hs, ?_⟩
      rw [← reduction_moebiusPoint_of_mem hS hal hbe hs hne, hv, redSome u _ (u.pow_mem m l), resPow u c m l]
  · rintro (⟨rfl, -⟩ | ⟨cb, rfl, sb, ⟨s, hs, rfl⟩, hv⟩)
    · exact ⟨none, Or.inl ⟨rfl, be, hbe, moebiusPoint_right_eq_infty _ _ hne⟩, rfl⟩
    · rw [← reduction_moebiusPoint_of_mem hS hal hbe hs hne] at hv
      rcases hm : moebiusPoint al be s with _ | v
      · rw [hm, hN] at hv
        exact absurd hv (by simp)
      · have vm := vMem hS hal hbe hne hs hm
        rw [hm, redSome u v vm, Option.some.injEq] at hv
        obtain ⟨c0, hc0⟩ := IsAlgClosed.exists_pow_nat_eq v hl.pos
        have m0 : c0 ∈ u := memPow u c0 hl.ne_zero (hc0 ▸ vm)
        have hr0 : res u c0 m0 ^ l = cb ^ l := by
          rw [← resPow u c0 m0 l (u.pow_mem m0 l), ← hv]
          exact resEq u hc0 _ _
        by_cases hcb : cb = 0
        · subst hcb
          rw [zero_pow hl.ne_zero, pow_eq_zero_iff hl.ne_zero] at hr0
          refine ⟨some c0, Or.inr ⟨c0, rfl, s, hs, by rw [hm, hc0]⟩, ?_⟩
          rw [redSome u c0 m0, hr0]
        · have hz : (res u c0 m0 / cb) ^ l = 1 := by
            rw [div_pow, hr0, div_self (pow_ne_zero l hcb)]
          obtain ⟨ξ, hξ, hξl, hξr⟩ := liftRk u hl hlu _ hz
          have h0 : res u c0 m0 ≠ 0 := by
            intro h
            rw [h, zero_pow hl.ne_zero] at hr0
            exact hcb (pow_eq_zero_iff hl.ne_zero |>.mp hr0.symm)
          have hξ0 : res u ξ hξ ≠ 0 := by rw [hξr]; exact div_ne_zero h0 hcb
          have hξne : ξ ≠ 0 := by rintro rfl; rw [zero_pow hl.ne_zero] at hξl; exact zero_ne_one hξl
          obtain ⟨hd, hdr⟩ := divMem u c0 ξ m0 hξ hξ0
          refine ⟨some (c0 / ξ), Or.inr ⟨c0 / ξ, rfl, s, hs, ?_⟩, ?_⟩
          · rw [hm, div_pow, hξl, div_one, hc0]
          · rw [redSome u _ hd, hdr, hξr]
            congr 1
            field_simp

theorem invariant_kummer_preimage (hl : l.Prime) (hlu : (l : ClosureResidueField u) ≠ 0) (hS : Inv u S) (hal : al ∈ S) (hbe : be ∈ S)
    (hne : al ≠ be) : Inv u (ovr l al be S) :=
  ⟨Or.inl ⟨rfl, be, hbe, moebiusPoint_right_eq_infty _ _ hne⟩, injOn_reduction_kummer_preimage hl hlu hS hal hbe hne⟩

end KummerPreimageReduction
end G
end PadicSections
