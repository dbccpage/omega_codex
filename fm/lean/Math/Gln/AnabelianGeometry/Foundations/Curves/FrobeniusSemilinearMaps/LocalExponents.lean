import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.LocalExponentExistence
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.LocalExponentStatements
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.PlaceIndicator
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.UnitCoefficientStatement

noncomputable section

namespace PadicSections
namespace G
namespace KappaUniquenessOrders

open InverseFrobeniusLinearOrders

theorem unif_eq {F : Type} [Field F] (v : ValuationSubring F) {t t' : F} (ht : OrdOne v t)
    (ht' : OrdOne v t') : v.valuation t' = v.valuation t :=
  le_antisymm (ht.2 t' ht'.1) (ht'.2 t ht.1)

theorem orderAtLeast_zpow_iff {F : Type} [Field F] (v : ValuationSubring F) {t : F} (ht : OrdOne v t)
    (h0 : v.valuation t ≠ 0) (a b : ℤ) : OrderAtLeast₃ v (t ^ a) b ↔ b ≤ a := by
  unfold OrderAtLeast₃
  constructor
  · intro h
    have h1 := h t ht
    rwa [map_zpow₀, zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 h0) ht.1] at h1
  · intro hab t' ht'
    rw [unif_eq v ht ht', map_zpow₀]
    exact (zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 h0) ht.1).2 hab

theorem ceil_key (p : ℕ) [NeZero p] (a b : ℤ)
    (h : ∀ j : ℤ, ⌈((j + a : ℤ) : ℚ) / p⌉ = ⌈((j + b : ℤ) : ℚ) / p⌉) : b ≤ a := by
  have hp : (0 : ℚ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have h1 := h (-a)
  simp only [neg_add_cancel, Int.cast_zero, zero_div, Int.ceil_zero] at h1
  have h3 : ((-a + b : ℤ) : ℚ) / p ≤ ((0 : ℤ) : ℚ) := Int.ceil_le.1 (le_of_eq h1.symm)
  have h4 : ((-a + b : ℤ) : ℚ) ≤ 0 := by
    have := (div_le_iff₀ hp).1 h3
    simpa using this
  have h5 : (-a + b : ℤ) ≤ 0 := by exact_mod_cast h4
  omega

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt] {y : Kt}

theorem localExponent_unique {p : ℕ} [NeZero p] (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (Dp : PsiSemilinearData.Dat Kt p)
    (P : B.HPlace k0 C) {t : C} (ht : OrdOne P.1 t) (h0 : P.1.valuation t ≠ 0) {ka ka' : ℤ}
    (h1 : KaP p C Dp P ka) (h2 : KaP p C Dp P ka') : ka = ka' := by
  have hS : ∀ a b : ℤ, {x : Kt | ∃ c : C, (c : Kt) = x ∧ OrderAtLeast₃ P.1 c a} =
      {x | ∃ c : C, (c : Kt) = x ∧ OrderAtLeast₃ P.1 c b} → a = b := by
    intro a b h
    have ha : ((t ^ a : C) : Kt) ∈ {x : Kt | ∃ c : C, (c : Kt) = x ∧ OrderAtLeast₃ P.1 c a} :=
      ⟨t ^ a, rfl, (orderAtLeast_zpow_iff P.1 ht h0 a a).2 le_rfl⟩
    have hb : ((t ^ b : C) : Kt) ∈ {x : Kt | ∃ c : C, (c : Kt) = x ∧ OrderAtLeast₃ P.1 c b} :=
      ⟨t ^ b, rfl, (orderAtLeast_zpow_iff P.1 ht h0 b b).2 le_rfl⟩
    rw [h] at ha
    rw [← h] at hb
    obtain ⟨c, hc, hc'⟩ := ha
    obtain ⟨d, hd, hd'⟩ := hb
    have e1 : c = t ^ a := Subtype.ext hc
    have e2 : d = t ^ b := Subtype.ext hd
    subst e1 e2
    have := (orderAtLeast_zpow_iff P.1 ht h0 a b).1 hc'
    have := (orderAtLeast_zpow_iff P.1 ht h0 b a).1 hd'
    omega
  have hc : ∀ j : ℤ, ⌈((j + ka : ℤ) : ℚ) / p⌉ = ⌈((j + ka' : ℤ) : ℚ) / p⌉ :=
    fun j => hS _ _ (by rw [← h1 j, ← h2 j])
  exact le_antisymm (ceil_key p ka' ka (fun j => (hc j).symm)) (ceil_key p ka ka' hc)

end KappaUniquenessOrders

namespace InverseFrobeniusLinearOrders

open KappaUniquenessOrders Classical

theorem auxiliaryDivisorExists_of (hKa : ExistsKappaAtEachPlace) (hSr : SSr) (hFF : IntermediateIsFunctionField) (hSi : KappaOverMarkedFinitePoints) (hOo : KappaOverInfinity) (hOff : KappaBoundOffSupport) : AuxiliaryDivisorExists := by
  intro p _ _ k0 Kt _ _ _ _ _ y C K1 n w w' Si Fs ga om D Dp hs
  let yC : C := ⟨y, FrobeniusDecompositionRestriction.y_mem C⟩
  have hyC : yC ∈ ElementsEqualTo C y := rfl
  have hEl : ∀ z ∈ ElementsEqualTo C y, z = yC := fun z hz => Subtype.ext hz
  obtain ⟨hfin, -, hyp237, -, -, hOoA⟩ := hSr p k0 Kt y C K1 n w w' Si Fs ga om D Dp hs yC hyC
  obtain ⟨yF, hyF, ⟨th, hMD⟩, -, -⟩ := hs.1.onC
  have hyF' : (yF : Kt) = y := hyF
  let ι : C →ₐ[k0] Kt := { C.val.toRingHom with commutes' := fun a => rfl }
  have hι : Function.Injective ι := ι.toRingHom.injective
  have htr : Transcendental k0 y := by
    have h := hMD.1
    rw [Transcendental, ← isAlgebraic_algHom_iff ι hι] at h
    simpa [Transcendental, ι, hyF'] using h
  have hFC : B.IsFunField k0 C := hFF k0 Kt y C hs.1.fun_field htr
  have GlobalHeckeOperator := (hKa p k0 Kt y C K1 n w w' Si Fs ga om D Dp hs).1
  let ka : B.HPlace k0 C → ℤ := fun P => Classical.choose (GlobalHeckeOperator P)
  have hka : ∀ P, KaP p C Dp P (ka P) := fun P => Classical.choose_spec (GlobalHeckeOperator P)
  let f : B.HPlace k0 C → ℤ := fun P =>
    if P.1 ∉ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs then 0 else if (∃ a ∈ Si, PlaceLiesOverPoint C a P) then 0 else if LiesOverInfinity C P then 1
    else ka P / ((p : ℤ) - 1) + 1
  have hsupp : (Function.support f).Finite := by
    apply (hfin.preimage (Subtype.val_injective.injOn)).subset
    intro (P : B.HPlace k0 C) hP
    by_contra h
    have h' : P.1 ∉ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs := h
    exact hP (show f P = 0 by simp only [f]; rw [if_pos h'])
  refine ⟨Finsupp.ofSupportFinite f hsupp, fun P => ?_⟩
  have hfP : (Finsupp.ofSupportFinite f hsupp) P = f P := rfl
  rw [hfP]
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  refine ⟨fun z hz hP => ?_, fun a ha hPa => ?_, fun hP => ?_, fun ka' hka' => ?_⟩
  · rw [hEl z hz] at hP; simp only [f]; rw [if_pos hP]
  · simp only [f]
    by_cases h1 : P.1 ∈ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs
    · rw [if_neg (not_not.2 h1), if_pos ⟨a, ha, hPa⟩]
    · rw [if_pos h1]
  · have h1 : P.1 ∈ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs := hyp237 P (Or.inl hP)
    have h2 : ¬ ∃ a ∈ Si, PlaceLiesOverPoint C a P := fun ⟨a, ha, hPa⟩ => hOoA P a ha hPa hP
    simp only [f]; rw [if_neg (not_not.2 h1), if_neg h2, if_pos hP]
  · by_cases h1 : P.1 ∈ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs
    · by_cases h2 : ∃ a ∈ Si, PlaceLiesOverPoint C a P
      · obtain ⟨a, ha, hPa⟩ := h2
        have e := hSi p k0 Kt y C K1 n w w' Si Fs ga om D Dp hs P a ha hPa ka' hka'
        have hf : f P = 0 := by simp only [f]; rw [if_neg (not_not.2 h1), if_pos ⟨a, ha, hPa⟩]
        rw [hf, e]; constructor <;> linarith
      · by_cases h3 : LiesOverInfinity C P
        · have e := hOo p k0 Kt y C K1 n w w' Si Fs ga om D Dp hs P h3 ka' hka'
          have hf : f P = 1 := by simp only [f]; rw [if_neg (not_not.2 h1), if_neg h2, if_pos h3]
          rw [hf, e]; constructor <;> linarith
        · obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hFC P
          have e : ka' = ka P := localExponent_unique C Dp P ht (B.Voc_unif_ne_zero P ht) hka' (hka P)
          have hf : f P = ka P / ((p : ℤ) - 1) + 1 := by
            simp only [f]; rw [if_neg (not_not.2 h1), if_neg h2, if_neg h3]
          rw [hf, e]
          have hq : (0 : ℤ) < (p : ℤ) - 1 := by linarith
          have a1 := Int.ediv_mul_le (ka P) hq.ne'
          have a2 := Int.lt_ediv_add_one_mul_self (ka P) hq
          constructor <;> nlinarith
    · have e := hOff p k0 Kt y C K1 n w w' Si Fs ga om D Dp hs P
        (fun z hz => by rw [hEl z hz]; exact h1) ka' hka'
      have hf : f P = 0 := by simp only [f]; rw [if_pos h1]
      rw [hf]; constructor <;> linarith [e.1, e.2]

end InverseFrobeniusLinearOrders
end G
end PadicSections
