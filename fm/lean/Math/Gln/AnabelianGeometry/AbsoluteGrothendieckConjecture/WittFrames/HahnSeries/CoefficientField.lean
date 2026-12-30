import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.HahnSeries.AdjoinNormBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IntermediateStatements

namespace AbsoluteGrothendieck.WittFrames.NormedHahnSeries
noncomputable section
open Polynomial

theorem coefficientProperties_holds₂ : CoefficientProperties := by
  intro p _ E _ _ _ _
  let S : Set (Subfield E) := {K | ∀ a ∈ K, ‖a‖ ≤ 1}
  have hch : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hc y hy
    refine ⟨sSup c, fun a ha => ?_, fun z hz => le_sSup hz⟩
    obtain ⟨s, hs, has⟩ := (Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ hc.directedOn).1 ha
    exact hcS hs a has
  have h0 : (ZMod.castHom (dvd_refl p) E).fieldRange ∈ S := by
    intro a ha
    obtain ⟨x, rfl⟩ := RingHom.mem_fieldRange.1 ha
    have hpow : (ZMod.castHom (dvd_refl p) E x) ^ p = ZMod.castHom (dvd_refl p) E x := by
      rw [← map_pow, ZMod.pow_card]
    by_contra hlt
    have := lt_self_pow₀ (not_le.1 hlt) (Fact.out : p.Prime).one_lt
    rw [← norm_pow, hpow] at this
    exact lt_irrefl _ this
  obtain ⟨m, -, hmax⟩ := zorn_le_nonempty₀ S hch _ h0
  have hmS : ∀ a ∈ m, ‖a‖ ≤ 1 := hmax.prop
  have hup : ∀ K : Subfield E, K ∈ S → m ≤ K → K ≤ m := fun K hK hle => hmax.2 hK hle
  have hac : IsAlgClosed m := by
    refine IsAlgClosed.of_exists_root m (fun P hPm hPi => ?_)
    have hdeg : (P.map (algebraMap m E)).degree ≠ 0 := by
      rw [degree_map]; exact (degree_pos_of_irreducible hPi).ne'
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (P.map (algebraMap m E)) hdeg
    have hy' : eval₂ (algebraMap m E) y P = 0 := by rwa [IsRoot, eval_map] at hy
    have hyi : IsIntegral m y := ⟨P, hPm, hy'⟩
    have hK'S : (algebraicClosure m E).toSubfield ∈ S :=
      fun a ha => nrm_le_one_of_isIntegral m hmS a ha
    have hle : m ≤ (algebraicClosure m E).toSubfield :=
      fun a ha => (algebraicClosure m E).algebraMap_mem ⟨a, ha⟩
    have hym : y ∈ m := hup _ hK'S hle hyi
    refine ⟨⟨y, hym⟩, (algebraMap m E).injective ?_⟩
    rw [← eval₂_at_apply, map_zero]
    exact hy'
  refine ⟨m, hac, hmS, fun y hy => ?_⟩
  by_contra hne
  have hfar : ∀ a ∈ m, 1 ≤ ‖y - a‖ := fun a ha => not_lt.1 (fun h => hne ⟨⟨a, ha⟩, h⟩)
  have hK'S : (IntermediateField.adjoin m {y}).toSubfield ∈ S :=
    fun a ha => adj_le m hmS y hy hfar a ha
  have hle : m ≤ (IntermediateField.adjoin m {y}).toSubfield :=
    fun a ha => (IntermediateField.adjoin m {y}).algebraMap_mem ⟨a, ha⟩
  have hym : y ∈ m := hup _ hK'S hle (IntermediateField.mem_adjoin_simple_self m y)
  have h1 := hfar y hym
  rw [sub_self, norm_zero] at h1
  exact absurd h1 (by norm_num)

end
end AbsoluteGrothendieck.WittFrames.NormedHahnSeries
