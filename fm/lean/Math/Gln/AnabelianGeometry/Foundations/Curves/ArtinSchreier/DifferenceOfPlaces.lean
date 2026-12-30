import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreier.CoordinateValuation
noncomputable section
open Classical Polynomial
namespace PadicSections.G.ArtinSchreierPicard
open PadicSections.B PadicSections.H PadicSections.G.ArtinSchreierPicard.ArtinSchreierExistence₂ PadicSections.G.ArtinSchreierPicard.FunctionFieldMap PadicSections.G.ArtinSchreierPicard.ArtinSchreierCoordinateIntegral PadicSections.G.ArtinSchreierPicard.ArtinSchreierValuations

theorem A2_of : A2 := by
  intro l k F _ _ _ Y w hA V V' hV hV' hne
  haveI : Fact l.Prime := ⟨hA.1⟩
  haveI := hA.2.2.1
  haveI := hA.2.2.2.1
  haveI : IsDomain (ArtinSchreierRing l k) := artinSchreier_ring_isDomain l k hA.2.1
  obtain ⟨a, ha, hVa⟩ := rootv hA V hV
  obtain ⟨b, hb, hVb⟩ := rootv hA V' hV'
  have huV := unifY hA V a hV hVa
  have huV' := unifY hA V' b hV' hVb
  have hab : a ≠ b := by
    rintro rfl
    exact hne (huV.2 V' hV' hVb).symm
  have hwne : ∀ c : k, w - algebraMap k F c ≠ 0 := fun c h => hA.2.2.2.2.1 (by
    rw [sub_eq_zero] at h; rw [h]; exact isAlgebraic_algebraMap c)
  constructor
  · intro h
    have h1 := ValuationPullbackPrincipal.pullback_place_difference_mem_prin hA V V' hne 1 h
    have hpb : pb hA V ≠ pb hA V' := fun e => hne (pb_injective₂ hA V V' e)
    have hu : IsUnif (pb hA V') (ArtinSchreierBaseCoord l k) := (ValuationPullbackPrincipal.unif_iff hA V' _).2 (by rw [phi_artinSchreierBaseCoord]; exact huV'.1)
    exact ArtinSchreierNonPrincipal.artinSchreier_single_sub_single_not_principal l k hA.2.1 _ _ hpb _ hu h1
  · refine ⟨(w - algebraMap k F a) / (w - algebraMap k F b), div_ne_zero (hwne a) (hwne b), fun U u hu => ?_⟩
    have hpos : U.1.valuation u ≠ 0 := Voc_unif_ne_zero U hu
    rw [map_div₀]
    have hYm : ∀ U : HPlace k F, Val U Y 0 → w ∈ U.1 := fun U hU => wmem hA U
      ((U.1.valuation_le_one_iff _).1 (by simpa [Val, PadicSections.V.IsValueAtPlace] using hU : U.1.valuation Y < 1).le)
    by_cases hUV : U = V
    · rw [hUV] at hu ⊢
      have h1 := vpt hA V a ha hV hVa u hu
      have h2 := artinSchreier_valuation_off hA V b hb (hYm V hV) (fun h => hne (huV'.2 V h.1 h.2))
      have hD : (Finsupp.single V 2 - Finsupp.single V' 2 : HDiv k F) V = 2 := by
        simp [Finsupp.single_apply, hne, Ne.symm hne]
      rw [hD, h1, h2, div_one]; norm_cast
    by_cases hUV' : U = V'
    · rw [hUV'] at hu ⊢
      have h1 := artinSchreier_valuation_off hA V' a ha (hYm V' hV') (fun h => hne (huV.2 V' h.1 h.2).symm)
      have h2 := vpt hA V' b hb hV' hVb u hu
      have hD : (Finsupp.single V 2 - Finsupp.single V' 2 : HDiv k F) V' = -2 := by
        simp [Finsupp.single_apply, hne, Ne.symm hne]
      rw [hD, h1, h2, zpow_neg, one_div]; norm_cast
    have hD : (Finsupp.single V 2 - Finsupp.single V' 2 : HDiv k F) U = 0 := by
      simp [Finsupp.single_apply, Ne.symm hUV, Ne.symm hUV']
    rw [hD, zpow_zero]
    by_cases hw : w ∈ U.1
    · rw [artinSchreier_valuation_off hA U a ha hw (fun h => hUV (huV.2 U h.1 h.2)), artinSchreier_valuation_off hA U b hb hw (fun h => hUV' (huV'.2 U h.1 h.2)), div_one]
    · rw [valuation_sub_const_of_not_mem U w hw a, valuation_sub_const_of_not_mem U w hw b]
      refine div_self ?_
      rw [Ne, Valuation.zero_iff]
      rintro rfl; exact hw (U.1.zero_mem)
end PadicSections.G.ArtinSchreierPicard
