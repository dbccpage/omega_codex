import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.RootIntegral

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem kummer_reduction_separates_places_of_restricts (hRU : Api_RedUnit5G.{0}) (hPl : KummerReductionRestricts) : KummerReductionSeparatesPlaces := by
  intro E _ O F _ _ Fb _ _ S l hset hl hlk R f hf hUl hnp F' _ _ _ _ y hy hgen Fb' _ _ _ _ yb hybl
    hgenb G' hnd' hrp' hcomap huniq hcompat hyb P hPS P₁ P₂ W' h₁ h₂ hR₁ hR₂
  have hE : IsAlgClosed E := hset.1
  have hk : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  obtain ⟨-, hunifF, hdivF, -, -, hdegF, -⟩ := CBaseT_base E F R.Gr.fun_F
  obtain ⟨-, -, -, -, -, hdegF', -⟩ := CBaseT_base E F' G'.fun_F
  obtain ⟨-, hunifFb, -, -, -, -, -⟩ := CBaseT_base _ Fb R.Gr.isFunField_reduction
  have hl0 : 0 < l := hl.pos
  have hres0 : R.Gr.res ⟨f, hf⟩ ≠ 0 := by
    intro h; apply hnp; exact ⟨0, by rw [zero_pow hl.ne_zero, h]⟩
  have hfunit : R.Gr.A.valuation f = 1 := by
    have h1 : ¬ R.Gr.A.valuation f < 1 := fun h => hres0 ((R.Gr.res_eq_zero ⟨f, hf⟩).2 h)
    exact le_antisymm ((R.Gr.A.valuation_le_one_iff _).2 hf) (not_lt.1 h1)
  have hnpF := not_exists_pow_eq_of_residue_not_pow R.Gr.A R.Gr.res l hl.ne_zero f hf hnp
  have hdeg : Module.finrank F F' = l := (kummerExtensionDegree_holds F F' l f y hl hnpF hy hgen).2
  have hdegb : Module.finrank Fb Fb' = l := (kummerExtensionDegree_holds Fb Fb' l _ yb hl hnp hybl hgenb).2
  obtain ⟨hf0, D, hD, hoff⟩ := hUl
  have hPdeg := hdegF P
  obtain ⟨t, ht⟩ := hunifF P
  have ht0 := isUnif_ne_zero₂ P ht
  have hdisc : ∀ a : F, a ≠ 0 → ∃ n : ℤ, P.1.valuation a = P.1.valuation t ^ n := by
    intro a ha
    obtain ⟨Da, hDa⟩ := hdivF a ha
    exact ⟨Da P, hDa P t ht⟩
  have hfm : P.1.valuation f = P.1.valuation t ^ (D P) := hD P t ht
  by_cases hdvd : (l : ℤ) ∣ D P
  · obtain ⟨k₀, hk₀⟩ := hdvd
    have hlE := natCast_ne_zero_of_ringChar_eq_residueField O hset.2.2.2.2 hlk
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed₂ hl0 hlE
    rcases place_eq_or_exists_kummer_conjugate P hPdeg P₁ P₂ (hdegF' P₁) (hdegF' P₂) h₁ h₂ ht0 ht.1 ht.2 hdisc hl0 hζ
      (hfm.trans (by rw [hk₀])) hy hgen hdeg with h | ⟨ξ, σ, hξl, hξ1, hσy, hrel⟩
    · exact h
    exfalso
    obtain ⟨⟨Wb, hRb, -⟩, hWun⟩ := R.h P hPdeg
    have hyA := mem_of_pow_eq_algebraMap_of_comap_eq R.Gr.A G'.A hcomap hl0 hf hy
    have hgenb' : IntermediateField.adjoin Fb ({G'.red y} : Set Fb') = ⊤ := by rw [hyb]; exact hgenb
    have hWb := hPl E O F Fb F' l Fb' hset hl hlk R.Gr R.nd f y hf hfunit hy hgen hdeg G' hnd' hyA
      hgenb' hdegb hcomap hcompat P P₁ Wb W' h₁ hRb hR₁
    have hRUi := hRU E O F Fb (closedRankOne_of_isClosedEquicharValuedField hset) inferInstance R.Gr R.nd R.h f D hf hfunit hD
      (fun V _ => hdegF V)
    have hdv := dvd_redDiv2_redPt2_of_dvd R hdegF l D hoff P hPS ⟨k₀, hk₀⟩
    have hWe : Wb = R.Gr.redPt2 R.h P (hdegF P) :=
      hWun Wb _ hRb (R.h P (hdegF P)).1.choose_spec.1
    rw [← hWe] at hdv
    obtain ⟨k₁, hk₁⟩ := hdv
    obtain ⟨tb, htb⟩ := hunifFb Wb
    have hfb : Wb.1.valuation (R.Gr.red f) = Wb.1.valuation tb ^ ((l : ℤ) * k₁) := by
      rw [hRUi Wb tb htb, hk₁]
    have hybl' : yb ^ l = algebraMap Fb Fb' (R.Gr.red f) := by rw [Defs_red_mem R.Gr hf]; exact hybl
    exact kummerReductionSep_contra hl0 hlk R.Gr G' hrp' hcomap huniq hcompat hf hy hyb hybl' hξl hξ1 σ
      hσy P₁ P₂ (hdegF' P₁) hrel W' hR₁ hR₂ Wb hWb (isUnif_ne_zero₂ Wb htb) hfb
  · exact Subtype.ext (valuationSubring_eq_of_kummer_ramified P.1 ht0 ht.1 ht.2 hdisc hl hfm hdvd hy hgen P₁.1 P₂.1 h₁ h₂)

end G
end PadicSections
