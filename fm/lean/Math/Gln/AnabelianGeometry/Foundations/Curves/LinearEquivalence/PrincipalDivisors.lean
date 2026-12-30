import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Statements

namespace PadicSections
namespace G

open B

theorem domCongr_mem_prin_of_reduced (hL3 : OrdinarityCriterion) (hL5 : ExistsNormalFormAvoiding) (hL6 : NonprincipalTranslateSeparates) (hdiv : NonzeroFunctionHasDivisor)
    (hdeg0 : PrincipalDivisorDegreeZeroAlgClosed) (hdm : PlaceBijectionPreservesDegree) (hmap : NormalFormPullback) (hred : PlaceBijectionPreservesReduced)
    (hadd : NormalFormAddReduced) (hm1 : NormalFormFirstRoundedSum) (hnp : NormalFormCoprimeCoefficient)
    (l : ℕ) (hl : l.Prime) (hl2 : l ≠ 2) (k F k' F' : Type) [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] [Field k'] [IsAlgClosed k'] [Field F'] [Algebra k' F'] (hF : IsFunField k F)
    (hF' : IsFunField k' F') (β : HPlace k F ≃ HPlace k' F') (S : F → F' → Prop)
    (BB : HDiv k F) (BB' : HDiv k' F') (hBB : IsHalfCanonicalDivisor BB) (hBB' : IsHalfCanonicalDivisor BB')
    (hin : LIn l k F k' F' β S BB BB') (h : F) (E0 : HDiv k F) (hh : h ≠ 0)
    (hE0 : IsDivOf k F h E0) (hr0 : IsReducedDivisor₂ E0) : Finsupp.domCongr β E0 ∈ Prin k' F' := by
  have hl3 : 3 ≤ l := by have := hl.two_le; omega
  have hlodd : l % 2 = 1 := Nat.odd_iff.mp (hl.odd_of_ne_two hl2)
  obtain ⟨h', hS⟩ := hin.tot h hh
  have hh' := (hin.nz h h' hS).2
  obtain ⟨Dh', hDh'⟩ := hdiv k' F' hF' h' hh'
  obtain ⟨t, ht⟩ := hin.div h h' E0 Dh' hS hE0 hDh'
  by_contra hne
  have htP : t ∉ Prin k' F' := by
    intro htP
    apply hne
    have h1 : Dh' ∈ Prin k' F' := ⟨h', hh', hDh'⟩
    have e : Finsupp.domCongr β E0 = Dh' - (l : ℤ) • t := by rw [ht]; abel
    rw [e]
    exact (Prin k' F').sub_mem h1 ((Prin k' F').zsmul_mem htP _)
  have hdE0 : E0.deg = 0 := hdeg0 k F hF E0 ⟨h, hh, hE0⟩
  have hdDh : Dh'.deg = 0 := hdeg0 k' F' hF' Dh' ⟨h', hh', hDh'⟩
  have hdb : HDiv.deg (Finsupp.domCongr β E0) = 0 := by rw [hdm k F k' F' hF hF' β E0, hdE0]
  have htd : t.deg = 0 := by
    have e1 : (degHom k' F') Dh' =
        (degHom k' F') (Finsupp.domCongr β E0) + (l : ℤ) * (degHom k' F') t := by
      rw [ht, map_add, map_zsmul, smul_eq_mul]
    have e2 : ∀ X : HDiv k' F', (degHom k' F') X = X.deg := fun X => rfl
    rw [e2, e2, e2, hdDh, hdb, zero_add] at e1
    have hl0 : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
    rcases mul_eq_zero.mp e1.symm with h0 | h0
    · exact absurd h0 hl0
    · exact h0
  obtain ⟨m, hmd, hmW, hmtW⟩ := hL6 k' F' hF' BB' hBB' t htd htP
  obtain ⟨N', hN'1, hN'off, ⟨f', hf', hDf'⟩, hN'M⟩ :=
    hL5 l hl hl2 k' F' hF' BB' hBB' m (Finsupp.domCongr β E0) hmd hmW
  obtain ⟨f, hS2⟩ := hin.tot' f' hf'
  have hf := (hin.nz f f' hS2).1
  obtain ⟨Df, hDf⟩ := hdiv k F hF f hf
  obtain ⟨u, hu⟩ := hin.div f f' Df _ hS2 hDf hDf'
  obtain ⟨N, hNs, -, hN1, hNoff⟩ := hmap l k F k' F' β (hdm k F k' F' hF hF' β) N'
  obtain ⟨D, hD⟩ : ∃ D : HDiv k F, D = (Finsupp.domCongr β).symm (m - u) := ⟨_, rfl⟩
  have hDfe : Df = N.sum + (l : ℤ) • D := by
    apply (Finsupp.domCongr β).injective
    rw [map_add, map_zsmul, hNs, hD, AddEquiv.apply_symm_apply]
    have e3 : Finsupp.domCongr β Df = N'.sum + (l : ℤ) • m - (l : ℤ) • u :=
      eq_sub_of_add_eq hu.symm
    rw [e3, smul_sub]
    abel
  have hDf2 : IsDivOf k F f (N.sum + (l : ℤ) • D) := by rw [← hDfe]; exact hDf
  have hOrdF' : IsNewPartOrdinary l BB' (N'.sum + (l : ℤ) • m) :=
    (hL3 l hl hl2 k' F' hF' BB' hBB' N' m ⟨f', hf', hDf'⟩).2 hN'M
  have hNP : LNotPow l Df := by rw [hDfe]; exact hnp l k F hl hl3 N D (hN1 hN'1)
  have hFieldOrderCondition : IsNewPartOrdinary l BB Df := (hin.ord f f' Df _ hS2 hDf hDf' hNP).2 hOrdF'
  have hMF : ∀ j : ℕ, 1 ≤ j → 2 * j < l → ¬ HasNonzeroRiemannRochSpace BB (N.M D j) := by
    rw [hDfe] at hFieldOrderCondition
    exact (hL3 l hl hl2 k F hF BB hBB N D ⟨f, hf, hDf2⟩).1 hFieldOrderCondition
  obtain ⟨N1, hN1s, hN1M, hN11⟩ := hadd l k F hl3 N E0 hr0 hdE0 (hNoff E0 hN'off)
  have hS3 := hin.mul f f' h h' hS2 hS
  have hDfh : IsDivOf k F (f * h) (N1.sum + (l : ℤ) • D) := by
    have e : N1.sum + (l : ℤ) • D = Df + E0 := by rw [hN1s, hDfe]; abel
    rw [e]; exact LIsDivOf_mul hDf hE0
  have hOrdFh : IsNewPartOrdinary l BB (N1.sum + (l : ℤ) • D) :=
    (hL3 l hl hl2 k F hF BB hBB N1 D ⟨f * h, mul_ne_zero hf hh, hDfh⟩).2
      (fun j hj1 hj2 => by rw [hN1M D j hj1 hj2]; exact hMF j hj1 hj2)
  have hDf'h' : IsDivOf k' F' (f' * h') ((N'.sum + (l : ℤ) • m) + Dh') := LIsDivOf_mul hDf' hDh'
  have hNPfh : LNotPow l (N1.sum + (l : ℤ) • D) := hnp l k F hl hl3 N1 D (hN11 (hN1 hN'1))
  have hOrdF'h' : IsNewPartOrdinary l BB' ((N'.sum + (l : ℤ) • m) + Dh') :=
    (hin.ord (f * h) (f' * h') _ _ hS3 hDfh hDf'h' hNPfh).1 hOrdFh
  obtain ⟨N1', hN1's, -, -⟩ := hadd l k' F' hl3 N' (Finsupp.domCongr β E0)
    (hred k F k' F' β E0 hr0) hdb hN'off
  have e2 : (N'.sum + (l : ℤ) • m) + Dh' = N1'.sum + (l : ℤ) • (m + t) := by
    rw [hN1's, ht, smul_add]; abel
  rw [e2] at hOrdF'h' hDf'h'
  have hM := (hL3 l hl hl2 k' F' hF' BB' hBB' N1' (m + t)
    ⟨f' * h', mul_ne_zero hf' hh', hDf'h'⟩).1 hOrdF'h' 1 le_rfl (by omega)
  rw [hm1 l k' F' hl3 hlodd N1' (m + t)] at hM
  exact hM hmtW

theorem domCongr_mem_prin_of_mem_prin (hL2 : ReducedPrincipalDivisorsGenerate) (hL3 : OrdinarityCriterion) (hL5 : ExistsNormalFormAvoiding) (hL6 : NonprincipalTranslateSeparates) (hdiv : NonzeroFunctionHasDivisor)
    (hdeg0 : PrincipalDivisorDegreeZeroAlgClosed) (hdm : PlaceBijectionPreservesDegree) (hmap : NormalFormPullback) (hred : PlaceBijectionPreservesReduced)
    (hadd : NormalFormAddReduced) (hm1 : NormalFormFirstRoundedSum) (hnp : NormalFormCoprimeCoefficient)
    (l : ℕ) (hl : l.Prime) (hl2 : l ≠ 2) (k F k' F' : Type) [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] [Field k'] [IsAlgClosed k'] [Field F'] [Algebra k' F'] (hF : IsFunField k F)
    (hF' : IsFunField k' F') (β : HPlace k F ≃ HPlace k' F') (S : F → F' → Prop)
    (BB : HDiv k F) (BB' : HDiv k' F') (hBB : IsHalfCanonicalDivisor BB) (hBB' : IsHalfCanonicalDivisor BB')
    (hin : LIn l k F k' F' β S BB BB') :
    ∀ X ∈ Prin k F, Finsupp.domCongr β X ∈ Prin k' F' := by
  have hle : Prin k F ≤ (Prin k' F').comap (Finsupp.domCongr β).toAddMonoidHom := by
    rw [hL2 k F hF, AddSubgroup.closure_le]
    rintro D ⟨hr, h, hh, hd⟩
    exact domCongr_mem_prin_of_reduced hL3 hL5 hL6 hdiv hdeg0 hdm hmap hred hadd hm1 hnp l hl hl2 k F k' F' hF hF'
      β S BB BB' hBB hBB' hin h D hh hd hr
  intro X hX
  exact hle hX

end G
end PadicSections
