import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.FiltrationDrop
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.CongruenceEstimate
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.ResidueSums
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.EtaleFibreStatements
import Gln.AnabelianGeometry.Foundations.Assembly.Implications.Chain

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfTrG

open KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

theorem geooftr_of (hA : WittFunctionFieldModel.GeoOfAx) (hT : GeoOfTrS.TrPts) (hF : GeoOfTrS.FrobPerm)
    (hW : GeoOfTrS.WittElementsIntegral) (hL : GeoOfTrU.TruncatedWittIsLocalRing) : WittFunctionFieldModel.GeoOfTr := by
  intro p _ k K _ _ _ _ _ hK y Fs th Fb hb om ha q _ hq I _ h hh hP hPs hf κ u hκu m hm hst
  rcases Nat.eq_zero_or_pos κ with rfl | hκ
  · refine ⟨0, ?_, ?_⟩
    · have : Subsingleton (PowerQuotientRing (TeichmullerWittSubring k om q) (p : TeichmullerWittSubring k om q) 0) := by
        rw [Ideal.Quotient.subsingleton_iff, pow_zero, Ideal.span_singleton_one]
      exact Subsingleton.elim _ _
    · rw [pow_zero, norm_one, ZeroMemClass.coe_zero, zero_add]
      unfold sm
      exact GeoOfTrG2.norm_finsum_le_one _ _ (fun x _ => GeoOfTrG2.norm_teichmuller_le_one₃ om _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hmono, -, hfree, -, -, -, -, hstab, hcon⟩ :=
    hA p k K hK y Fs th Fb hb om ha q hq I hP hf
  have hn : 1 ≤ u.length := le_trans hκ hκu
  have hwlen : ((List.replicate m u).flatten).length = m * u.length := GeoOfTrG3.len_rep u m
  have hκw : κ ≤ ((List.replicate m u).flatten).length := by
    rw [hwlen]; nlinarith
  have hw0 : (List.replicate m u).flatten ≠ [] := by
    intro e
    have := congrArg List.length e
    rw [hwlen, List.length_nil] at this
    nlinarith
  have eT : (GeoOf om hP hf).toModel.ModelWordOperator κ u ^ m =
      (GeoOf om hP hf).toModel.ModelWordOperator κ (List.replicate m u).flatten :=
    GeoOfTrWp.wordPow_holds _ _ _ _ κ u m
  have hst' : ∀ x ∈ (GeoOf om hP hf).toModel.L κ,
      (GeoOf om hP hf).toModel.ModelWordOperator κ (List.replicate m u).flatten x ∈ (GeoOf om hP hf).toModel.L κ :=
    eT ▸ hst
  rw [GeoOfTrG1.trace_congr _ _ _ eT hst hst']
  haveI : IsLocalRing (PowerQuotientRing (TeichmullerWittSubring k om q) (p : TeichmullerWittSubring k om q) κ) := by
    have := hL p k om ha q 1 κ hq hκ
    rwa [pow_one] at this
  obtain ⟨N₀, hN₀⟩ := hT p k K hK y Fs th Fb hb om ha q hq I h hh hP hPs hf κ hκ _ hκw
  have hkeep := GeoOfTrG1.tw_keep (GeoOf om hP hf).toModel κ ((GeoOf om hP hf).F κ)
    ((GeoOf om hP hf).N κ) (hmono κ) (fun d m hm a ha => hcon κ d m hm a ha) (List.replicate m u).flatten
  have hdrop := GeoOfTrG1.tw_drop (GeoOf om hP hf).toModel κ ((GeoOf om hP hf).F κ)
    ((GeoOf om hP hf).N κ) (hmono κ) (fun d m hm a ha => hcon κ d m hm a ha) _ hw0
  have hch := PadicSections.G.StableImageTraceChain.chain_holds _ _ ((GeoOf om hP hf).toModel.ModelWordOperator κ (List.replicate m u).flatten)
    ((GeoOf om hP hf).F κ) ((GeoOf om hP hf).N κ) (max N₀ ((GeoOf om hP hf).N κ)) (le_max_right _ _)
    (hmono κ) (fun m => ⟨(hfree κ m).1, (hfree κ m).2.1⟩) (fun m => (hfree κ m).2.2) hdrop hkeep
  obtain ⟨tt, htt⟩ := Ideal.Quotient.mk_surjective
    (LinearMap.trace _ _ (((GeoOf om hP hf).toModel.ModelWordOperator κ (List.replicate m u).flatten).restrict hst'))
  refine ⟨tt, htt.symm, ?_⟩
  have key := hN₀ (max N₀ ((GeoOf om hP hf).N κ)) (le_max_left _ _)
    (hkeep _ (le_max_right _ _)) tt (by rw [htt]; exact hch.symm)
  have hFr := hF p k K om (NonUnitPlacesOfTranslates k y Fs) (q ^ ((List.replicate m u).flatten).length) (κ - 1)
    (∏ i, h i ^ ModelConstruction.xw (List.replicate m u).flatten i)
  rw [← hq] at hFr
  rw [hFr] at key
  obtain ⟨f0, hf0⟩ : ∃ f0 : ℕ, 1 ≤ f0 ∧ q = p ^ f0 := by
    haveI := Fintype.ofFinite k
    obtain ⟨n, -, hn⟩ := FiniteField.card k p
    exact ⟨n, n.2, by rw [hq, Nat.card_eq_fintype_card, hn]⟩
  have hq2 : 2 ≤ q := by
    rw [hf0.2]
    exact (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)
  have hq2u : 2 ≤ q ^ u.length := hq2.trans (Nat.le_self_pow (by omega) q)
  rw [GeoOfTrG4.teichmuller_residueSum_eq om (NonUnitPlacesOfTranslates k y Fs) h (fun i => (hh i).2) u m hq2u]
  refine GeoOfTrG2.norm_add_le_of_norm_mul_sub_le _ κ (Nat.one_le_iff_ne_zero.mpr (by positivity)) _ _ (hW p k om q _ tt.2) ?_ key
  generalize ((List.replicate m u).flatten).length = L at hκw ⊢
  have e : q ^ L = p ^ (f0 * L) := by rw [hf0.2, ← pow_mul]
  rw [e, Nat.cast_pow]
  refine GeoOfTrG2.norm_ppow_le _ _ ?_
  calc κ ≤ L := hκw
    _ ≤ f0 * L := Nat.le_mul_of_pos_left _ hf0.1

end GeoOfTrG
end G
end PadicSections
