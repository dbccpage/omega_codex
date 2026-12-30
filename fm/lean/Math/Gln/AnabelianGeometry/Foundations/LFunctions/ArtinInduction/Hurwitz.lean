import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.HurwitzLimits
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.HurwitzLemmas
import Gln.AnabelianGeometry.Foundations.LFunctions.Vanishing.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.RootStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem artin_unramifiedHurwitzFormula_of (hFin : FunctionFieldDivisorFiniteness) (hHKr : HeckeLFunctionRoots) (hInd : ArtinInductionPowerSumFormula) : UnramifiedHurwitzFormula := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hE N _ hNo hNin _ hNl C hCc η M ch hH ka' _ hF' r hr
    hn j pi' hpi' g' K0' om' ψ' hE' M' ch' hOK
  have hFP : DivisorPlaceFiniteness ka K := hFin ka K hE.1
  have : CharP ka' p := charP_subfield_fixedField (ka := ka) (K := K) p (preimageSubgroupGalois N C) ka'
  obtain ⟨Bp, Bm, ht, hn1, hc, -, -⟩ := hHKr l p hp hlp ka K g K0 om ψ pi hE M ch hH
  obtain ⟨Bp', Bm', ht', hn1', hc', -, -⟩ :=
    hHKr l p hp hlp ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) g' K0' om' ψ' pi' hE' M' ch' hOK.1
  have hI := hInd l p hp hlp ka K g K0 om ψ pi hE N hNo hNin hNl C hCc η M ch hH ka' hF' r hr hn j
    pi' hpi' M' ch' hOK
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, pow_zero] at hr
      exact absurd hr (Finite.one_lt_card (α := ka')).ne'
    · exact h
  have hU : ∀ b ∈ Bp + Bm + Bp' + Bm', ‖b‖ = 1 := by
    intro b hb
    simp only [Multiset.mem_add] at hb
    rcases hb with ((hb | hb) | hb) | hb
    · exact hn1 b (Multiset.mem_add.mpr (Or.inl hb))
    · exact hn1 b (Multiset.mem_add.mpr (Or.inr hb))
    · exact hn1' b (Multiset.mem_add.mpr (Or.inl hb))
    · exact hn1' b (Multiset.mem_add.mpr (Or.inr hb))
  have key := mul_card_sub_eq_of_powerSum_limit l C.index r hr0 Bp Bm Bp' Bm' hU
    (fun m => tS pi (HeckeConductorPlaces M ch) (fun g => indFun C η (QuotientGroup.mk g)) ch m)
    (fun m => tS pi (HeckeConductorPlaces M ch)
      (fun g => indFun C η (QuotientGroup.mk' N g) - indFun C η 1) ch m)
    (fun m hm hrm => by
      have hmr : 1 ≤ m / r := Nat.div_pos (Nat.le_of_dvd hm hrm) hr0
      rw [(hI m hm).1, if_pos hrm, (ht' (m / r) hmr).1])
    (fun m hm => by
      have hs := finite_places_notMem_deg_dvd hFP (HeckeConductorPlaces M ch) m hm
      rw [← (ht m hm).1, ← tS_const_of_finite pi _ ch m hs, ← indFun_one_eq_index₂ C η]
      simp only [QuotientGroup.mk'_apply]
      rw [← tS_sub pi _ ch m hs]
      ring)
    (fun δ hδ => van_holds l ka K hFP pi (HeckeConductorPlaces M ch) ch hH.1 (HE.GK K ⧸ N) hNl
      (QuotientGroup.mk' N) (indFun C η) δ hδ)
  rw [← hc, ← hc']
  exact key

end FunctionFieldLFunctionRoots
end G
end PadicSections
