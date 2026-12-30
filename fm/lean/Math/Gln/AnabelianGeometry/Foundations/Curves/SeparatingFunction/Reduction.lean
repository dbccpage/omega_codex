import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Statement
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Lemmas
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.ProductStatement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical
open PadicSections.G.GrdNineDGlue

theorem grdNineDGlue_main (hS : PowerOfSeparatingElement) (hC : MobiusConstantsExist) (hT : MobiusProductTrichotomyIntegral)
    (hP : TranscendentalVanishesAtSomePlace) (hW : CompositeValuationWithValue) (hG : NonconstantReductionGaussValuation)
    (hI : IntegralOfMemValuationRings) (hO : ValueConstantOnClass) : ExistsSeparatingFunctionNonempty := by
  intro k₁ L _ _ _ p O z₀ hset Y hYne hY
  obtain ⟨β, β', hβ, hβ', hI1, hI2⟩ := hC k₁ L p O z₀ hset Y hY
  obtain ⟨hac, hp, hchar, hfin, hff, -, -⟩ := hset
  have : Fact p.Prime := ⟨hp⟩
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k₁ L).injective p
  set Z := mobiusRatioProduct Y β β' with hZ
  have hne : ∀ y ∈ Y, y ≠ algebraMap k₁ L β ∧ y ≠ algebraMap k₁ L β' := fun y hy =>
    ⟨fun h => hY y hy ⟨β, h.symm⟩, fun h => hY y hy ⟨β', h.symm⟩⟩
  have hTri := hT k₁ L O Y β β' hβ hβ' hne hI1
  simp only [← hZ] at hTri
  obtain ⟨y₀, hy₀⟩ := hYne
  have htr : Transcendental k₁ (y₀ - algebraMap k₁ L β) := by
    intro ha
    obtain ⟨c, hc⟩ := hff.2.2 _ ha
    exact hY y₀ hy₀ ⟨c + β, by rw [map_add, hc]; ring⟩
  obtain ⟨V₀, hV₀c, hV₀⟩ := hP k₁ L _ htr
  have hV₀a : GrdNineDAdm O V₀ := adm_of (fun c _ => hV₀c c)
  obtain ⟨hZ0, hZV₀⟩ := (hTri V₀ hV₀a).1 ⟨y₀, hy₀, hV₀⟩
  have hZnr : Z ∉ Set.range (algebraMap k₁ L) := by
    rintro ⟨c, hc⟩
    exact not_mem_of_inv_lt hZ0 hZV₀ (hc ▸ hV₀c c)
  obtain ⟨b, z, hzZ, hztr, hzsep⟩ := hS p hp k₁ L hac hchar hff Z hZnr
  have hpb : p ^ b ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hz0 : z ≠ 0 := by
    rintro rfl; exact hZ0 (by rw [← hzZ, zero_pow hpb])
  have hBm : ∀ y ∈ Y, ∀ V : ValuationSubring L, GrdNineDAdm O V → z ∈ V →
      (y - algebraMap k₁ L β)⁻¹ ∈ V := by
    intro y hy V hV hzV
    by_contra hc
    obtain ⟨hZ0', hZV⟩ := (hTri V hV).1 ⟨y, hy, lt_of_inv_not_mem hc⟩
    exact not_mem_of_inv_lt hZ0' hZV (hzZ ▸ V.pow_mem hzV _)
  have hBm' : ∀ y ∈ Y, ∀ V : ValuationSubring L, GrdNineDAdm O V → z⁻¹ ∈ V →
      (y - algebraMap k₁ L β')⁻¹ ∈ V := by
    intro y hy V hV hzV
    by_contra hc
    have hZV := (hTri V hV).2.2 ⟨y, hy, lt_of_inv_not_mem hc⟩
    refine inv_not_mem_of_lt hZ0 hZV ?_
    rw [← hzZ, ← inv_pow]; exact V.pow_mem hzV _
  have hGz : ∀ W : ValuationSubring L, GrdGauss O z W → W.valuation z = 1 := by
    intro W hW
    have := hW.2 Polynomial.X (fun i => by
      rw [Polynomial.coeff_X]; split_ifs
      · exact O.one_mem
      · exact O.zero_mem) ⟨1, by rw [Polynomial.coeff_X_one, map_one]⟩
    rwa [Polynomial.aeval_X] at this
  have hGadm : ∀ W : ValuationSubring L, GrdGauss O z W → GrdNineDAdm O W := by
    intro W hW
    refine adm_of (fun c hc => ?_)
    have : c ∈ W.comap (algebraMap k₁ L) := by rw [hW.1]; exact hc
    exact this
  have hGzm : ∀ W : ValuationSubring L, GrdGauss O z W → z ∈ W := fun W hW =>
    (W.valuation_le_one_iff z).1 (hGz W hW).le
  have hGzi : ∀ W : ValuationSubring L, GrdGauss O z W → z⁻¹ ∈ W := fun W hW =>
    (W.valuation_le_one_iff _).1 (by rw [map_inv₀, hGz W hW, inv_one])
  refine ⟨z, ⟨hac, hp, hchar, hfin, hff, hztr, hzsep⟩, ?_, ?_, ?_⟩
  ·
    intro σ hσ
    have himg : Y.image σ = Y := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        exact hσ y hy
      · rw [Finset.card_image_of_injective _ σ.injective]
    have hσZ : σ Z = Z := by
      rw [hZ, mobiusRatioProduct, map_prod]
      conv_rhs => rw [← himg]
      rw [Finset.prod_image (fun x _ y _ h => σ.injective h)]
      refine Finset.prod_congr rfl (fun y _ => ?_)
      rw [map_div₀, map_sub, map_sub, AlgEquiv.commutes, AlgEquiv.commutes]
    have h1 : (σ z - z) ^ (p ^ b) = 0 := by
      rw [sub_pow_char_pow, ← map_pow, hzZ, hσZ, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff hpb |>.1 h1)
  ·
    intro ι _ Wv Fb _ _ res hD P Q hPQ y hy
    refine hO k₁ L O z ι Wv Fb res hD P Q hPQ y β β' hβ hβ' (hne y hy).1 (hne y hy).2 ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · refine hI k₁ L z _ (fun V hVc hzV => hBm y hy V (adm_of (fun c _ => hVc c)) hzV)
    · exact fun W hW => hBm y hy W (hGadm W hW) (hGzm W hW)
    · refine hI k₁ L z⁻¹ _ (fun V hVc hzV => hBm' y hy V (adm_of (fun c _ => hVc c)) hzV)
    · exact fun W hW => hBm' y hy W (hGadm W hW) (hGzi W hW)
  ·
    rintro W hWc ⟨y, hyY, hyW, hyc⟩
    have hWa : GrdNineDAdm O W := adm_of (fun c hc => by
      have : c ∈ W.comap (algebraMap k₁ L) := by rw [hWc]; exact hc
      exact this)
    have hZW : Z ∈ W := (hTri W hWa).2.1 (by
      rintro ⟨y', hy', h'⟩
      exact hI2 W hWc ⟨y, hyY, hyW, hyc⟩ y' hy' h')
    have hzW : z ∈ W := mem_of_pow_mem hpb (hzZ ▸ hZW)
    refine hG k₁ L hac O W z hWc hzW (fun c hc => ?_)
    have hle : W.valuation (z - algebraMap k₁ L c) ≤ 1 :=
      (W.valuation_le_one_iff _).2 (W.sub_mem hzW (hWa.1 c hc))
    rcases lt_or_eq_of_le hle with hlt | heq
    · exfalso
      have hlt' : W.valuation (Z - algebraMap k₁ L (c ^ (p ^ b))) < 1 := by
        rw [map_pow, ← hzZ, ← sub_pow_char_pow, map_pow]
        exact pow_lt_one' hlt hpb
      obtain ⟨R, hRW, hRc, hRy⟩ := hW k₁ L hac O W hWc y hyW hyc β hβ
      have hRa : GrdNineDAdm O R := adm_of hRc
      obtain ⟨-, hZR⟩ := (hTri R hRa).1 ⟨y, hyY, hRy⟩
      refine not_mem_of_inv_lt hZ0 hZR ?_
      have h1 := mem_of_lt_of_le hRW hlt'
      have h2 := hRc _ (O.pow_mem hc (p ^ b))
      simpa using R.add_mem _ _ h1 h2
    · exact heq

end G
end PadicSections
