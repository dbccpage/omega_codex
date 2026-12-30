import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrincipalDivisorTransfer.Statement

namespace PadicSections
namespace G

open B

theorem domCongr_sub_mem_principal_of_isPrimeDegreePair (hgb : KummerGenusLowerBound) (hP : PrimeDegreeFunctionLemma) (hdm : PlaceBijectionPreservesDegree)
    (l : ℕ) (hl : l.Prime) (k F k' F' : Type) [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] [Field k'] [IsAlgClosed k'] [Field F'] [Algebra k' F'] (hF : IsFunField k F)
    (hF' : IsFunField k' F') (hlk : (l : k) ≠ 0) (hlk' : (l : k') ≠ 0)
    (β : HPlace k F ≃ HPlace k' F') (hin : PartnerKummerCovers l k F k' F' β)
    (A B : HDiv k F) (m : ℕ) (hAB : IsPrimeDegreePair l A B m) (hX : A - B ∈ Prin k F) :
    Finsupp.domCongr β (A - B) ∈ Prin k' F' := by
  obtain ⟨h, hh⟩ := hX
  have hm2 : 2 ≤ m := hAB.2.2.2.2.2.1.two_le
  have hl2 : 2 ≤ l := hl.two_le
  have hml : m < l ^ m := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hl2 m)
  obtain ⟨C, f', N', C', g, hdiv, hRR, hRR', z, hz⟩ := hin.kummerCover₂ h A B m m hAB hh.2 hml
  have hgb' := hgb l hl k F hF hlk m m h A B hAB hh.2 C g hRR
  have hlt : ((m : ℤ) - 1) ^ 2 < g := by
    have h1 : (m : ℤ) < (l : ℤ) ^ m := by exact_mod_cast hml
    have h2 : (2 : ℤ) ≤ m := by exact_mod_cast hm2
    nlinarith
  have hdA := hdm k F k' F' hF hF' β A
  have hdB := hdm k F k' F' hF hF' β B
  have hAB' : IsPrimeDegreePair l (Finsupp.domCongr β A) (Finsupp.domCongr β B) m := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hAB
    refine ⟨fun V => ?_, fun V => ?_, fun V => ?_, hdA.trans h4, hdB.trans h5, h6, h7⟩
    · simpa [Finsupp.domCongr_apply] using h1 (β.symm V)
    · simpa [Finsupp.domCongr_apply] using h2 (β.symm V)
    · simpa [Finsupp.domCongr_apply] using h3 (β.symm V)
  rw [map_sub]
  exact hP l hl k' F' hF' hlk' m m f' _ _ N' hAB' hml hdiv C' g hRR' hlt z hz

theorem domCongr_mem_principal_of_mem_principal (hL2 : ReducedPrincipalDivisorsGenerate) (hgb : KummerGenusLowerBound) (hP : PrimeDegreeFunctionLemma)
    (hpr : PrimeDegreesGenerate) (hdm : PlaceBijectionPreservesDegree)
    (l : ℕ) (hl : l.Prime) (k F k' F' : Type) [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] [Field k'] [IsAlgClosed k'] [Field F'] [Algebra k' F'] (hF : IsFunField k F)
    (hF' : IsFunField k' F') (hlk : (l : k) ≠ 0) (hlk' : (l : k') ≠ 0)
    (β : HPlace k F ≃ HPlace k' F') (hin : PartnerKummerCovers l k F k' F' β) :
    ∀ X ∈ Prin k F, Finsupp.domCongr β X ∈ Prin k' F' := by
  have hle : Prin k F ≤ (Prin k' F').comap (Finsupp.domCongr β).toAddMonoidHom := by
    rw [hL2 k F hF, AddSubgroup.closure_le]
    rintro D ⟨hr, hD⟩
    have hc := hpr l hl k F hF D hr hD
    have hle2 : AddSubgroup.closure {X | ∃ (A B : HDiv k F) (m : ℕ), IsPrimeDegreePair l A B m ∧
        X = A - B ∧ X ∈ Prin k F} ≤ (Prin k' F').comap (Finsupp.domCongr β).toAddMonoidHom := by
      rw [AddSubgroup.closure_le]
      rintro X ⟨A, B, m, hAB, rfl, hX⟩
      exact domCongr_sub_mem_principal_of_isPrimeDegreePair hgb hP hdm l hl k F k' F' hF hF' hlk hlk' β hin A B m hAB hX
    exact hle2 hc
  intro X hX
  exact hle hX

end G
end PadicSections
