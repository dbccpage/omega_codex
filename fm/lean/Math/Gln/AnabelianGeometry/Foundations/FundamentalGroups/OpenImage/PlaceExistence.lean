import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.IntegralPlace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.ValuationExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.FinitePartPlace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.FinitePart
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.GaloisPart

noncomputable section

namespace PadicSections
namespace G

open IntegralNontrivialPlace

theorem lgpL7OFinPlaceStmtPf : LgpL7OFinPlaceStmt := by
  intro p _ T hT
  classical
  let C : Finset (RatFunc (ZMod p)) := T.biUnion fun t =>
    (Finset.range ((minpoly (RatFunc (ZMod p)) t⁻¹).natDegree + 1)).image
      fun n => (minpoly (RatFunc (ZMod p)) t⁻¹).coeff n
  obtain ⟨v0, hv0, hC⟩ := placeQ C
  obtain ⟨W', hW'⟩ := ptAvgVal_ext (E := HE.Cl (RatFunc (ZMod p))) v0
  have hcoe : ∀ c ∈ v0, algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) c ∈ W' := by
    intro c hc
    have : c ∈ W'.comap (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))) := hW' ▸ hc
    exact this
  have hint : ∀ t ∈ T, t⁻¹ ∈ W' := by
    intro t ht
    set P := minpoly (RatFunc (ZMod p)) t⁻¹ with hP
    have hPm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
    have hcoef : ∀ n, P.coeff n ∈ v0 := by
      intro n
      by_cases hn : n ≤ P.natDegree
      · apply hC
        rw [Finset.mem_biUnion]
        exact ⟨t, ht, Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        exact v0.zero_mem
    have hl : P.map (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))) ∈
        Polynomial.lifts W'.toSubring.subtype := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, hcoe _ (hcoef n)⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hPm.map _)
    have hi : IsIntegral W'.toLocalSubring.toSubring t⁻¹ := by
      refine ⟨q, hqm, ?_⟩
      have : (q.map W'.toSubring.subtype).eval t⁻¹ = 0 := by
        rw [hq, Polynomial.eval_map, ← Polynomial.aeval_def]
        exact minpoly.aeval _ _
      rw [Polynomial.eval_map] at this
      exact this
    exact LocalSubring.mem_of_isMax_of_isIntegral W'.isMax_toLocalSubring hi
  refine ⟨W'.comap (HE.kz (F := ZMod p) p).val.toRingHom, ?_, ?_⟩
  · intro htop
    apply hv0
    ext y
    simp only [ValuationSubring.mem_top, iff_true]
    have hy : (⟨algebraMap (RatFunc (ZMod p)) _ y, (HE.kz (F := ZMod p) p).algebraMap_mem y⟩ :
        HE.kz (F := ZMod p) p) ∈ W'.comap (HE.kz (F := ZMod p) p).val.toRingHom := by
      rw [htop]; exact ValuationSubring.mem_top _
    have hy2 : algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) y ∈ W' := hy
    have : y ∈ W'.comap (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))) := hy2
    rw [hW'] at this
    exact this
  · intro W hW t ht hlt
    have ht0 := (hT t ht).1
    have htk := (hT t ht).2
    have hinv : (⟨t⁻¹, (HE.kz (F := ZMod p) p).inv_mem htk⟩ : HE.kz (F := ZMod p) p) ∈
        W'.comap (HE.kz (F := ZMod p) p).val.toRingHom := hint t ht
    rw [← hW] at hinv
    have hW1 : t⁻¹ ∈ W := hinv
    have hle : W.valuation t⁻¹ ≤ 1 := (W.valuation_le_one_iff _).mpr hW1
    rw [map_inv₀] at hle
    have hpos : 0 < W.valuation t := (Valuation.pos_iff _).mpr ht0
    exact absurd hlt (not_lt.mpr ((inv_le_one₀ hpos).mp hle))

theorem openImageFinitePart_holds : OpenImageFinitePart := openImageFinitePart_of_place lgpL7OFinPlaceStmtPf

theorem of_In (hI : OpenImageInertiaPart) : ConditionalOpenImage :=
  conditionalOpenImage_of_finite_galois_inertia openImageFinitePart_holds openImageGaloisPart_holds hI

end G
end PadicSections
