import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.LocalExponentExistence
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.LocalExponents
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.ImageOfIdealPowers
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.LocalExponentStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.IntermediateFunctionField

noncomputable section

namespace PadicSections
namespace G
namespace KappaAtInfinityAndFinitePoints

open InverseFrobeniusLinearOrders DiscretePlaceValuationBounds PsiLocalImage

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt] {y : Kt}

theorem tr {p : ℕ} [NeZero p] (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (Dp : PsiSemilinearData.Dat Kt p)
    (DC : PsiSemilinearData.Dat C p) (hrel : ∀ c : C, ((PsiSemilinearData.psi DC c : C) : Kt) = PsiSemilinearData.psi Dp (c : Kt))
    (P : B.HPlace k0 C) (ka : ℤ)
    (hl : ∀ j : ℤ, PsiSemilinearData.psi DC '' {x | OrderAtLeast₃ P.1 x j} = {x | OrderAtLeast₃ P.1 x ⌈((j + ka : ℤ) : ℚ) / p⌉}) :
    KaP p C Dp P ka := by
  intro j
  ext x
  constructor
  · rintro ⟨x0, ⟨c, rfl, hc⟩, rfl⟩
    have h3 : PsiSemilinearData.psi DC c ∈ PsiSemilinearData.psi DC '' {x | OrderAtLeast₃ P.1 x j} := ⟨c, hc, rfl⟩
    rw [hl j] at h3
    exact ⟨PsiSemilinearData.psi DC c, hrel c, h3⟩
  · rintro ⟨c, rfl, hc⟩
    have h3 : c ∈ PsiSemilinearData.psi DC '' {x | OrderAtLeast₃ P.1 x j} := by rw [hl j]; exact hc
    obtain ⟨c0, hc0, hc0e⟩ := h3
    refine ⟨c0, ⟨c0, rfl, hc0⟩, ?_⟩
    rw [← hrel c0]
    exact congrArg Subtype.val hc0e

theorem setup (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p)
    (hs : FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp) :
    B.IsFunField k0 C ∧ Transcendental k0 y ∧ ∃ DC : PsiSemilinearData.Dat C p, AddL.IsFrobeniusDecompositionBy DC ⟨y, FrobeniusDecompositionRestriction.y_mem C⟩ ∧
      ∀ c : C, ((PsiSemilinearData.psi DC c : C) : Kt) = PsiSemilinearData.psi Dp (c : Kt) := by
  have : IsGalois (RationalBaseField₂ k0 y) Kt := hs.1.galois
  have : FiniteDimensional (RationalBaseField₂ k0 y) Kt := KummerReductionSourceData.finiteDimensional_adjoin_of_isSeparable₂ hs.1.fun_field y inferInstance
  obtain ⟨DC, hDC, hrel⟩ := FrobeniusDecompositionRestriction.exists_restricted_frobenius_decomposition C Dp hs.2.2
  obtain ⟨yF, hyF, ⟨th, hMD⟩, -, -⟩ := hs.1.onC
  have hyF' : (yF : Kt) = y := hyF
  let ι : C →ₐ[k0] Kt := { C.val.toRingHom with commutes' := fun a => rfl }
  have hι : Function.Injective ι := ι.toRingHom.injective
  have htr : Transcendental k0 y := by
    have h := hMD.1
    rw [Transcendental, ← isAlgebraic_algHom_iff ι hι] at h
    simpa [Transcendental, ι, hyF'] using h
  exact ⟨intermediate_isFunctionField k0 Kt y C hs.1.fun_field htr, htr, DC, hDC, hrel⟩


theorem kappaOverInfinity_holds : KappaOverInfinity := by
  intro p _ _ k0 Kt _ _ _ _ _ y C K1 n w w' Si Fs ga om D Dp hs P hP ka hka
  obtain ⟨hFC, htr, DC, hDC, hrel⟩ := setup p k0 Kt y C K1 n w w' Si Fs ga om D Dp hs
  have : CharP C p := charP_of_injective_algebraMap (algebraMap k0 C).injective p
  set yC : C := ⟨y, FrobeniusDecompositionRestriction.y_mem C⟩ with hyC
  have hy1 : 1 < P.1.valuation yC := hP yC rfl
  have hlt : P.1.valuation yC⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hy1
  have hPl : P.1 ∈ KummerReductionSourceData.PlacesOverSubfield (K := C) k0 := ⟨P.2.2, P.2.1⟩
  have hEl : yC⁻¹ ∈ ElementsEqualTo C y⁻¹ := by
    show ((yC⁻¹ : C) : Kt) = y⁻¹
    rw [IntermediateField.coe_inv]
  have ht : OrdOne P.1 yC⁻¹ := (hs.1.unr P.1 hPl).2 yC⁻¹ hEl hlt
  obtain ⟨t0, ht0⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hFC P
  have e0 : P.1.valuation t0 = P.1.valuation yC⁻¹ := KappaUniquenessOrders.unif_eq P.1 ht ht0
  have h0 : P.1.valuation yC⁻¹ ≠ 0 := e0 ▸ B.Voc_unif_ne_zero P ht0
  have hdisc : ∀ x : C, x ≠ 0 → ∃ e : ℤ, P.1.valuation x = P.1.valuation yC⁻¹ ^ e := fun x hx => by
    obtain ⟨m, hm⟩ := KappaExistenceDiscretePlaces.disc hFC P ht0 x hx
    exact ⟨m, by rw [hm, e0]⟩
  have hl := fun j => locInf P.1 ht h0 DC hDC.1 hdisc (by rw [hDC.2]) 0 rfl j
  exact KappaUniquenessOrders.localExponent_unique C Dp P ht h0 hka (tr C Dp DC hrel P 0 hl)

theorem kappaOverMarkedFinitePoints_holds : KappaOverMarkedFinitePoints := by
  intro p _ _ k0 Kt _ _ _ _ _ y C K1 n w w' Si Fs ga om D Dp hs P a ha hPa ka hka
  obtain ⟨hFC, htr, DC, hDC, hrel⟩ := setup p k0 Kt y C K1 n w w' Si Fs ga om D Dp hs
  have : CharP C p := charP_of_injective_algebraMap (algebraMap k0 C).injective p
  set yC : C := ⟨y, FrobeniusDecompositionRestriction.y_mem C⟩ with hyC
  set tC : C := yC - algebraMap k0 C a with htCd
  have htC : tC ∈ ElementsEqualTo C (y - algebraMap k0 Kt a) := rfl
  have hlt : P.1.valuation tC < 1 := hPa tC htC
  have hPl : P.1 ∈ KummerReductionSourceData.PlacesOverSubfield (K := C) k0 := ⟨P.2.2, P.2.1⟩
  have ht : OrdOne P.1 tC := (hs.1.unr P.1 hPl).1 a ha tC htC hlt
  obtain ⟨t0, ht0⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hFC P
  have e0 : P.1.valuation t0 = P.1.valuation tC := KappaUniquenessOrders.unif_eq P.1 ht ht0
  have h0 : P.1.valuation tC ≠ 0 := e0 ▸ B.Voc_unif_ne_zero P ht0
  have hdisc : ∀ x : C, x ≠ 0 → ∃ e : ℤ, P.1.valuation x = P.1.valuation tC ^ e := fun x hx => by
    obtain ⟨m, hm⟩ := KappaExistenceDiscretePlaces.disc hFC P ht0 x hx
    exact ⟨m, by rw [hm, e0]⟩
  obtain ⟨b, hb⟩ := Finite.surjective_of_injective (frobenius k0 p).injective a
  rw [frobenius_def] at hb
  have ha0 : a ≠ 0 := fun h => hs.1.zero (h ▸ ha)
  have hb0 : b ≠ 0 := by
    intro h; apply ha0; rw [← hb, h, zero_pow (NeZero.ne p)]
  have hB : P.1.valuation (algebraMap k0 C b) = 1 := PadicSections.V.CPDeg1_vconst P hb0
  have htt : tC = DC.y - (algebraMap k0 C b) ^ p := by
    rw [hDC.2, ← map_pow, hb]
  have hl := fun j => locPt P.1 ht h0 DC hDC.1 hdisc (algebraMap k0 C b) hB htt (1 - p) rfl j
  exact KappaUniquenessOrders.localExponent_unique C Dp P ht h0 hka (tr C Dp DC hrel P (1 - p) hl)

end KappaAtInfinityAndFinitePoints
end G
end PadicSections
