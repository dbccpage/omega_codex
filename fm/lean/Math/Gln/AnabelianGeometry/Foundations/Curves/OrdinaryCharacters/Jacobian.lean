import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.JacobianStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem largeOrderClassesJacobianData_of (hgen : GenericInjOnSection) (hcnt : LargeOrderPointsAvoidZeros) (hB1 : B1) (hB2 : B2) (hB3 : B3) (hCa0 : CartierOperatorStatement) :
    LargeOrderClassesJacobianData := by
  intro p l _ k Ω _ _ _ hp hlp hU Fk _ _ M hM Δ T Φ d η iJ hJd hTok
  have hl : l.Prime := Fact.out
  obtain ⟨n, f, hf, hn, hf0, hI⟩ := hgen p k Ω hp hU M.C hM.2.1 Δ T Φ d η iJ hJd hTok
  obtain ⟨i₀, hi⟩ := hcnt p l k Ω hp hlp hU M.C hM.2.1 T Φ d η iJ hJd hTok n f hf hn hf0
  refine ⟨max i₀ 1, fun i hi' => ?_⟩
  obtain ⟨τ₀, hord, hfa⟩ := hi i (le_of_max_le_left hi')
  have hi1 : 1 ≤ i := le_of_max_le_right hi'
  have hΛ : ∀ Y : T.M, Y ∈ T.Λ ↔ (iJ Y : M.C.Dv) ∈ B.Prin Ω M.C.F := hJd.2.2.2.2.1
  have hcl : ∀ (N : ℕ) (Y : T.M), N • ZarhinThetaJacobians.cl T Y = 0 ↔ N • Y ∈ T.Λ := fun N Y => by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  have hiN : ∀ (N : ℕ) (Y : T.M), (iJ (N • Y) : M.C.Dv) = N • (iJ Y : M.C.Dv) := fun N Y => by
    rw [map_nsmul, AddSubgroup.coe_nsmul]
  set X : M.C.Dv := (iJ τ₀ : M.C.Dv) with hXdef
  set m := l ^ (2 * i) with hm
  have hX0 : X ∈ B.DegreeZeroDivisors Ω M.C.F := (iJ τ₀).2
  have hmX : m • X ∈ B.Prin Ω M.C.F := by
    rw [← hiN, ← hΛ, ← hcl, ← hord]; exact addOrderOf_nsmul_eq_zero _
  have hpm : ¬ p ∣ m := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hp hl).mp (hp.dvd_of_dvd_pow h)
    exact hlp this.symm
  obtain ⟨D₀, hD₀⟩ := hB3 p k Ω hp hU Fk M hM T Φ d η iJ hJd hTok X m hX0 hmX hpm
  have hprinK : ∀ E : B.HDiv k Fk, E ∈ B.Prin k Fk ↔ M.md E ∈ B.Prin Ω M.C.F := fun E => by
    constructor
    · rintro ⟨g, hg0, hg⟩
      exact ⟨M.j g, (map_ne_zero M.j).mpr hg0, (hB1 p k Ω hp hU Fk M hM g E hg0).mp hg⟩
    · exact hB2 p k Ω hp hU Fk M hM E
  have key : ∀ N : ℕ, N • (QuotientAddGroup.mk D₀ : B.Pic k Fk) = 0 ↔ N • ZarhinThetaJacobians.cl T τ₀ = 0 := by
    intro N
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, hprinK, modelDivisor_nsmul, hcl, hΛ, hiN]
    refine (mem_iff_mem_of_sub_mem _ ?_).symm
    rw [← smul_sub]
    exact AddSubgroup.nsmul_mem _ hD₀ N
  refine ⟨QuotientAddGroup.mk D₀, ?_, ?_⟩
  · rw [← hord]; exact addOrderOf_eq_addOrderOf_iff.mpr key
  intro a D hla hD
  set τ : T.M := -(a • τ₀) with hτ
  have hfτ : f τ ≠ 0 := by
    have h1 := hfa (-(a : ℤ)) (by
      rw [dvd_neg]; exact fun h => hla (Int.natCast_dvd_natCast.mp h))
    rwa [neg_smul, natCast_zsmul] at h1
  have hpτ : p • τ ∉ T.Λ := by
    intro h
    rw [hτ, smul_neg, ← mul_smul] at h
    have h2 : (p * a) • ZarhinThetaJacobians.cl T τ₀ = 0 := (hcl _ _).mpr (by simpa using T.Λ.neg_mem h)
    have h3 := addOrderOf_dvd_of_nsmul_eq_zero h2
    rw [hord] at h3
    have h4 : l ∣ p * a := (dvd_pow_self l (by omega)).trans h3
    rcases (Nat.Prime.dvd_mul hl).mp h4 with h5 | h5
    · exact hlp ((Nat.prime_dvd_prime_iff_eq hl hp).mp h5)
    · exact hla h5
  have hInj := hI τ hfτ hpτ
  have e2 : -((iJ τ : M.C.Dv)) = a • X := by
    rw [hτ, map_neg, AddSubgroup.coe_neg, neg_neg, hiN]
  rw [e2] at hInj
  obtain ⟨g₁, hg₁0, hg₁⟩ := QuotientAddGroup.eq.mp (hD.trans (QuotientAddGroup.mk_nsmul _ D₀ a).symm).symm
  have hE1 : M.md (-(a • D₀) + D) ∈ B.Prin Ω M.C.F := (hprinK _).mp ⟨g₁, hg₁0, hg₁⟩
  have hadd : M.md (a • D₀) + M.md (-(a • D₀) + D) = M.md D := by
    rw [← md_map_add₂, add_neg_cancel_left]
  have hE : M.md D - a • X ∈ B.Prin Ω M.C.F := by
    have e3 : M.md D - a • X = M.md (-(a • D₀) + D) - a • (X - M.md D₀) := by
      rw [← hadd, modelDivisor_nsmul, smul_sub]; abel
    rw [e3]
    exact AddSubgroup.sub_mem _ hE1 (AddSubgroup.nsmul_mem _ hD₀ a)
  obtain ⟨F, hF0, hF⟩ := hE
  have hmul := (hCa0 p k k Ω hp hU M.C hM.2.1.1 Δ).2.1.2.1
  refine cartier_injOn_of_sub_nsmul Δ p hmul F hF0 _ _ hF ?_
  have e4 : p • M.md D - p • (M.md D - a • X) = p • (a • X) := by rw [smul_sub, sub_sub_cancel]
  rwa [e4]

end PadicSections.G.Mv
